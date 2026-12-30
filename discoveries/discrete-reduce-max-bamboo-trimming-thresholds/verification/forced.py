"""Independent exact replay of the two tie-free examples using last-cut times."""

def check(h, stem, end, peak_day, peak_height, total):
    if min(h) <= 0 or sum(h) != total or peak_height <= 2*total:
        raise ValueError("bad parameters")
    last = [0]*len(h)
    seen = {}
    peaks = []
    gap = peak_height
    for day in range(1,end+1):
        ages = tuple(day-t for t in last)
        if ages in seen:
            raise ValueError(("earlier return",seen[ages],day-1))
        seen[ages] = day-1
        x = tuple(r*a for r,a in zip(h,ages))
        m = max(x)
        j = x.index(m)
        margin = m-max(x[:j]+x[j+1:])
        if margin <= 0:
            raise ValueError(("tie",day,ages,x))
        gap = min(gap,margin)
        if m > 2*total:
            peaks.append((day,m))
        if peak_day-4 <= day <= peak_day:
            print("day",day,"winner",j,"height",m,"margin",margin,"ages",ages)
        last[j] = day
    repeat = tuple(end+1-t for t in last)
    if seen.get(repeat) != stem or peaks != [(peak_day,peak_height)]:
        raise ValueError(("mismatch",repeat,seen.get(repeat),peaks))
    print("verified",len(h),"rates, S",total,"minimum winning margin",gap,
          "returned after",end,"cuts to",stem,"period",end-stem,"pre-cut ages",repeat)
    print("peaks",peaks,"recurrent",bool(peak_day>stem))

if __name__ == "__main__":
    check((11685,3187,2656,2274,1925,797,423,422),260,388,59,46740,23369)
    check((10567,2882,2402,2202,1001,725,333,318,262,232,209),
          935,1902,1602,42268,21133)
