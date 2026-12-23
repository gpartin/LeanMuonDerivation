module

public import C19Core.Step

/-! The exact zero-spatial-momentum restriction of both native V3.7 forces. -/
@[expose] public section

namespace LeanMuon
open LeanDirac LeanGauge
noncomputable section

/-- Both fields are constant across space. Their full complex triplets remain live. -/
def homogeneous {S : Type} (p c : C3) : State S := ⟨fun _ => p, fun _ => c⟩

/-- The coefficient of the native on-site χ variation. -/
def wellSlope (y : ℝ) : ℝ := substrateRadialWellFirstVariation 19 y 1

open scoped Classical in
private theorem probe_pair {S : Type} (v : C3) (x i : S) (j : Fin 3) (z : ℂ) :
    c3RealPair v (probe x j z i) = if i = x then (v j * star z).re else 0 := by
  classical
  by_cases h : i = x
  · subst i
    unfold c3RealPair
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [probe]
    · intro k _ hk
      simp [probe, hk]
  · simp [probe, h, c3RealPair]

private theorem homogeneous_variation {S E : Type} [Fintype S] [Fintype E]
    (p c : C3) (bond : E → Bond S) (v : State S) :
    substratePotentialFirstVariation 19 (homogeneous p c) v bond =
      ∑ i : S, ((wellSlope (density c) + density p) * c3RealPair c (v.chi i) +
        (density c + density p) * c3RealPair p (v.psi i)) := by
  have ha (b : Bond S) : bondAreaDifference (homogeneous p c) b = 0 := by
    funext j
    simp [bondAreaDifference, homogeneous, difference]
  have hc (b : Bond S) : chiBondDifference (homogeneous p c) b = 0 := by
    funext j
    simp [chiBondDifference, homogeneous, difference]
  have hz (v : C3) : c3RealPair 0 v = 0 := by simp [c3RealPair]
  simp only [substratePotentialFirstVariation, exteriorAreaBondFirstVariation,
    substrateChiSpringBondFirstVariation, ha, hc, hz, Finset.sum_const_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [substrateSitePotentialFirstVariation, homogeneous, wellSlope,
    substrateRadialWellFirstVariation]
  ring

private theorem sum_probe_pair {S : Type} [Fintype S] (v : C3)
    (x : S) (j : Fin 3) (z : ℂ) :
    (∑ i : S, c3RealPair v (probe x j z i)) = (v j * star z).re := by
  classical
  simp [probe_pair]

/-- The complete first variation yields homogeneous accelerations on every
finite bond geometry, in particular the weighted reciprocal C19 lattice.
The directed area and spring terms vanish at first order because both base
bond differences are zero for a spatially homogeneous configuration. -/
theorem homogeneous_acceleration {S E : Type} [Fintype S] [Fintype E]
    (bond : E → Bond S) (p c : C3) :
    acceleration (homogeneous p c) bond =
      homogeneous
        (c3ScaleReal (-(density c + density p)) p)
        (c3ScaleReal (-(wellSlope (density c) + density p)) c) := by
  have hz (v : C3) : c3RealPair v 0 = 0 := by simp [c3RealPair]
  have hp (x : S) (j : Fin 3) (z : ℂ) :
      substratePotentialFirstVariation 19 (homogeneous p c) ⟨probe x j z, 0⟩ bond =
        (density c + density p) * (p j * star z).re := by
    simp only [homogeneous_variation, Pi.zero_apply, hz, mul_zero, zero_add]
    rw [← Finset.mul_sum, sum_probe_pair]
  have hc (x : S) (j : Fin 3) (z : ℂ) :
      substratePotentialFirstVariation 19 (homogeneous p c) ⟨0, probe x j z⟩ bond =
        (wellSlope (density c) + density p) * (c j * star z).re := by
    simp only [homogeneous_variation, Pi.zero_apply, hz, mul_zero, add_zero]
    rw [← Finset.mul_sum, sum_probe_pair]
  apply congrArg₂ State.mk
  · funext x j
    apply Complex.ext <;>
      simp only [force, hp] <;>
      simp [c3ScaleReal, Complex.mul_re, Complex.mul_im] <;> ring
  · funext x j
    apply Complex.ext <;>
      simp only [force, hc] <;>
      simp [c3ScaleReal, Complex.mul_re, Complex.mul_im] <;> ring

private theorem density_eq_zero_iff (p : C3) : density p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext j
    have hi : Complex.normSq (p j) ≤ density p := by
      unfold density
      exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (p i)) (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp (le_antisymm (h ▸ hi) (Complex.normSq_nonneg _))
  · rintro rfl
    simp [density]

/-- The homogeneous time-independent native fixed points have Ψ = 0.
The time-independent χ field is either zero or lies on the radius-19 vacuum. -/
theorem homogeneous_static_iff {S E : Type} [Fintype S] [Nonempty S] [Fintype E]
    (bond : E → Bond S) (p c : C3) :
    acceleration (homogeneous p c) bond = homogeneous 0 0 ↔
      p = 0 ∧ (c = 0 ∨ density c = 361) := by
  rw [homogeneous_acceleration]
  let x : S := Classical.choice inferInstance
  constructor
  · intro h
    have hp : p = 0 := by
      by_contra hnp
      have dp : 0 < density p :=
        lt_of_le_of_ne (density_nonnegative p) (Ne.symm fun e => hnp ((density_eq_zero_iff p).mp e))
      have hcoef : -(density c + density p) ≠ 0 := by linarith [density_nonnegative c]
      apply hnp
      funext j
      have eq := congrArg (fun q : State S => q.psi x j) h
      exact (mul_eq_zero.mp (show ((-(density c + density p) : ℝ) : ℂ) * p j = 0
        from eq)).resolve_left (by exact_mod_cast hcoef)
    refine ⟨hp,?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      by_contra hy
      have hs : wellSlope (density c) ≠ 0 := by
        unfold wellSlope substrateRadialWellFirstVariation
        norm_num
        exact sub_ne_zero.mpr hy
      apply hc
      funext j
      have eq := congrArg (fun q : State S => q.chi x j) h
      have eq' : ((-wellSlope (density c) : ℝ) : ℂ) * c j = 0 := by
        simpa [homogeneous, c3ScaleReal, hp, density] using eq
      exact (mul_eq_zero.mp eq').resolve_left (by exact_mod_cast neg_ne_zero.mpr hs)
  · rintro ⟨rfl, h | h⟩
    · subst c
      change homogeneous (c3ScaleReal _ c3Zero) (c3ScaleReal _ c3Zero) =
        homogeneous c3Zero c3Zero
      rw [c3_scale_zero, c3_scale_zero]
    · have hw : wellSlope (density c) = 0 := by
        rw [h]
        norm_num [wellSlope, substrateRadialWellFirstVariation]
      have dz : density (0 : C3) = 0 := by simp [density]
      rw [hw, dz]
      change homogeneous (c3ScaleReal _ c3Zero) (c3ScaleReal (-(0 + 0)) c) =
        homogeneous c3Zero c3Zero
      simp

end
end LeanMuon
