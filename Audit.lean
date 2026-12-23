import LeanMuonDerivation
import Mathlib.Util.AssertNoSorry

open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  for i in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[i]!
    if mod.getRoot == `LeanMuonDerivation then
      logInfo m!"LEAN_MUON_AUDITED {mod}"
      for decl in env.header.moduleData[i]!.constNames do
        unless (env.find? decl).isSome do
          throwError "Missing compiled declaration {decl}"
        for ax in (← Lean.collectAxioms decl) do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unexpected axiom {ax} in {decl}"

#check LeanGauge.acceleration
#check LeanGauge.advance
#check LeanMuon.clockAmplitude
#check LeanMuon.homogeneous_static_iff
#check LeanMuon.occupied_at_native_step
#check LeanMuon.transverse_force_along_line
