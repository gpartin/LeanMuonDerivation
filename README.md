# LeanMuonDerivation

Can the fixed C19 action support a second spin-one-half rest branch with a
predicted dimensionless mass ratio? This Lean project starts on the
spatially homogeneous sector. It uses the native coupled update with
both complex fields and the pinned C19Core action.

## First result

On a homogeneous static background, Ψ vanishes. The nonzero static
χ vacuum has magnitude 19, giving the uniform Ψ tangent a single
positive rest frequency of 19 in native units.

An exact occupied family also exists with χ stationary and Ψ rotating
in place. For χ density `y` its matter squared-frequency parameter is
`y + 1083 (1 - y/361)^5`. Two exact backgrounds yield distinct
values, so selecting the background selects this coefficient. On each
background the homogeneous transverse Ψ directions share that
coefficient. Its square root is at most √3 times the vacuum reference
frequency in the same native time units. At a finite time step this is
the stiffness parameter of the centered oscillator, rather than the
raw phase angle divided by the step.

The remaining coupled modes and their spin readouts are open. The
result gives a constraint on direct transverse candidates on this family.
See [the plan and proof provenance](PLAN.md).

## Verification

Use Lean 4.36.0 and the committed Lake manifest. A standalone checkout
can use `lake exe cache get` followed by `python -B verify.py`. In a
configured [C19Workspace](https://github.com/gpartin/C19Workspace), use
`python -X utf8 c19.py verify LeanMuonDerivation`. The audit checks all
local compiled declarations against Lean's standard axiom allowlist.

The project depends on [C19Core at the reviewed revision](https://github.com/gpartin/C19Core/tree/0bf8f898a7d44ce08b3eb03e52262fed489e6a40).
The verifier follows that project's compiled audit pattern.
Research direction is human-led and Lean implementation is AI-assisted.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
