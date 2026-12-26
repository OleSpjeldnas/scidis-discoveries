"""Check the archived counts and replay the square and first eight subroots."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import sys

sys.dont_write_bytecode = True
import replay

base = Path(__file__).resolve().parent
raw = (base.parent / 'artifacts/certificate.json').read_bytes()
def require(ok):
    if not ok:
        raise ValueError("certificate or replay check failed")

require(hashlib.sha256(raw).hexdigest() == 'ead98ea2bbc9330f7f39b4daf11cfbd6f94f2ff60bf97a447fdda39f826aad5a')
data = json.loads(raw)
require(data['source_sha256'] == {
    name: hashlib.sha256((base / name).read_bytes()).hexdigest()
    for name in replay.SOURCES})
require(data['all_strides_certified'] and data['strides'] == 32)
require(data['subroots_done'] == data['subroots_total'] == 15984)
require(len(data['stride_output_sha256']) == 32)
counts = data['leaves_by_kind_summed_over_strides']
require(sum(counts.values()) - 31*(1712+453) == 9908238)
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / 'verify')
    subprocess.run(['c++', '-std=c++17', '-O3', '-ffp-contract=off',
                    str(base/'main.cpp'), '-o', exe], check=True)
    for i in range(8):
        result = subprocess.run([exe,'1','15984',str(i)], check=True,
                                capture_output=True, text=True)
        ok, n, leaves, nodes = replay.parse(result.stdout)
        require(ok and n == 1 and nodes > 0)
        require(2*(sum(leaves.values())-1712-453) == nodes+1)
print("Certificate consistent. Square and 8 subroots certified.")
