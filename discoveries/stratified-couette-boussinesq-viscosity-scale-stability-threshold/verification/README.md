# Arithmetic checks for T1

## Run

From the discovery directory run `python3 -I verification/check.py`.

## Requirements

Use Python 3.10 or later with assertions enabled. Only the standard library is required.

## What is checked

The script evaluates selected identities on rational inputs, checks nonzero residuals after deliberate changes and computes the largest supplied cubic and quartic exponents.

## How to inspect the evidence

Compare the inputs and assertions in sections 1A through 1E of the script with the numbered formulas in the paper. Inspect section 1F alongside Propositions 3.1 and 4.4. Successful execution prints 1, 137/72 and 7/72 for the two losses and remaining margin.

## Scope and limitations

The tests cover finite examples and arithmetic on supplied powers. Readers must check the derivation of those powers and uniform estimates analytically. The original floating-point diagnostics are omitted because one recovery calculation was incorrect.
