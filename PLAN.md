# Rest-spectrum derivation

The target is a second stable spin-one-half rest branch on the same
background as the free electron branch, with a dimensionless rest-energy
ratio fixed by the theory. The empirical ratio is held out of the model,
theorems and tests. Compare it only after a candidate passes the algebraic
and state-selection gates.

## Action and proof discovery

C19Core is pinned at `0bf8f898a7d44ce08b3eb03e52262fed489e6a40`.
The source is the native action: complex C3 Ψ and χ, onsite sixth-power
χ-density well, directed face and edge exterior-area and χ-spring
bonds, unit χ inertia, and the centered update. The authority hashes
are `aa0c54a4adb7a4cc34732a7f4ed6f0c84dc24c1792cdfc629b66cb1da963bc76`
for the v40.5 lock and
`57b5efb0c7a2121d3c7c0f8bdf1db5f8d5d82b0e47b166c90dded42c4a61cb33`
for the framework specification.

- Reuse `LeanGauge.acceleration` and `LeanGauge.advance` at the core
  pin. The scalar `Stage1Native.V2.clock_recurrence` is in a legacy
  non-module dependency. The owner derives the unit scalar turn
  directly from the centered characteristic polynomial so the project
  can use the module-based core. The missing implication is the exact
  application to the spatially homogeneous full-vector action, followed
  by a spectrum distinction at zero momentum.
- The core's `LeanEinstein.FlatClock.flat_rotating_step_iff` and
  `HandoffTests.populated_free` supply an infinite aligned family.
  They use an incident-site formulation. Prove the analogous result
  in the native finite update, where the perturbing directions can
  vary independently at every site. A homogeneous field makes every
  directed bond difference vanish before summing the first variation.
- The public free Dirac authority is `b9a928a71746a23a154c91f3211110e12fe18a22`
  and its action/rest bridge is at C19FieldSectors
  `04d1a57326b30c368095cc8e95f18757ae48890e`. The local discovery
  identified `LeanDirac.uniform_action_dirac_has_both_cubical_copies`
  at `0885f746890bd0c57875f0812130f3cba810ba01`. The spinor readout
  there concerns the vacuum tangent. Its spin interpretation cannot be
  imported for a new occupied state without proving an intertwining.

## Stages

1. Reduce the exact C19 update on spatially homogeneous complex triplets.
   Determine the homogeneous static backgrounds and evaluate the spatially
   uniform Ψ tangent on those backgrounds.
2. Construct a family with χ stationary and Ψ rotating in place. Derive
   the Ψ phase coefficient and the uniform transverse response. Check
   if its value is selected by the action and if the two independent
   Ψ directions have distinct coefficients on the same background.
3. Classify the remaining zero-momentum modes of both live fields on
   occupied histories. Distinguish phase and radial motion, carrier
   shifts and discrete-time aliases. A distinct frequency requires a
   spin-one-half readout and a same-background electron comparison.
4. If an isolated candidate survives, derive its rest-energy ratio on
   the same clock and check the held-out observation. A family that
   depends on an unselected population does not make a mass prediction.

## First proof outcome

Stages 1 and 2 are proved in the stated homogeneous scopes. The
stationary-χ family has variable transverse Ψ stiffness across backgrounds
and a common stiffness across transverse directions on each background.
The obstruction is shared stiffness and nonselection of the population.
The next open implication is a classification of the coupled modes in one
rotating frame, with the original readout and one reference time unit.
