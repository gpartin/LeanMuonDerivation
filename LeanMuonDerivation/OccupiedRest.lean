module

public import LeanMuonDerivation.Homogeneous

/-! The stationary-χ, uniformly rotating-Ψ family and its transverse rest response. -/
@[expose] public section

namespace LeanMuon
open LeanDirac LeanGauge
noncomputable section

/-- Real part of the unit phase multiplier fixed by the centered step. -/
def phaseCos (h k : ℝ) : ℝ := 1 - h^2*k/2

/-- The initial density `x` sets amplitude; the unit step is fixed by the recurrence. -/
def clockAmplitude (x h k : ℝ) (n : ℕ) : ℂ :=
  (⟨phaseCos h k, Real.sqrt (1 - phaseCos h k ^ 2)⟩ : ℂ)^n *
    ((Real.sqrt x : ℝ) : ℂ)

private theorem clock_norm (x h k : ℝ) (n : ℕ) (band : phaseCos h k ^ 2 ≤ 1) :
    Complex.normSq (clockAmplitude x h k n) = Complex.normSq ((Real.sqrt x : ℝ) : ℂ) := by
  have hu : Complex.normSq (⟨phaseCos h k, Real.sqrt (1 - phaseCos h k ^ 2)⟩ : ℂ) = 1 := by
    rw [Complex.normSq_apply]
    change phaseCos h k * phaseCos h k + _ = 1
    rw [← sq (Real.sqrt _), Real.sq_sqrt (sub_nonneg.mpr band)]
    ring
  simp [clockAmplitude, Complex.normSq_mul, map_pow, hu]

private theorem clock_recurrence (x h k : ℝ) (n : ℕ) (band : phaseCos h k ^ 2 ≤ 1) :
    clockAmplitude x h k (n+2) = 2 * clockAmplitude x h k (n+1) -
      clockAmplitude x h k n + (h : ℂ)^2 * (-(k : ℂ) * clockAmplitude x h k (n+1)) := by
  let a := phaseCos h k
  let b := Real.sqrt (1-a^2)
  let z : ℂ := ⟨a,b⟩
  have hb : b^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr band)
  have hz : z^2 = (2*(a : ℂ))*z - 1 := by
    apply Complex.ext <;> simp [z, sq, Complex.mul_re, Complex.mul_im]
    · linear_combination -hb
    · ring
  have ha : (a : ℂ) = 1-(h : ℂ)^2*(k : ℂ)/2 := by
    dsimp [a, phaseCos]
    push_cast
    rfl
  change z^(n+2)*(Real.sqrt x : ℂ) =
    2*(z^(n+1)*(Real.sqrt x : ℂ))-z^n*(Real.sqrt x : ℂ)+
      (h : ℂ)^2*(-(k : ℂ)*(z^(n+1)*(Real.sqrt x : ℂ)))
  simp only [pow_add, pow_one]
  rw [hz, ha]
  ring

/-- Standard squared rest coefficient of Ψ on the homogeneous orbit. -/
def matterRate (y : ℝ) : ℝ := y - wellSlope y

private theorem density_mul (z : ℂ) (v : C3) :
    density (fun j => z * v j) = Complex.normSq z * density v := by
  simp only [density, Complex.normSq_mul, Finset.mul_sum]

/-- The two complex directions are independent. Every site has the same
fields, so even nonaligned homogeneous directions give zero bond differences. -/
def occupiedHistory {S : Type} (h y : ℝ) (p c : C3) (n : ℕ) : State S :=
  homogeneous (fun j => clockAmplitude (-wellSlope y) h (matterRate y) n * p j)
    (c3ScaleReal (Real.sqrt y) c)

theorem occupied_readings {S : Type} (h y : ℝ) (p c : C3)
    (hp : density p = 1) (hc : density c = 1) (hy : 0 ≤ y) (hw : wellSlope y ≤ 0)
    (band : phaseCos h (matterRate y)^2 ≤ 1) (n : ℕ) (x : S) :
    density ((occupiedHistory h y p c n).psi x) = -wellSlope y ∧
      density ((occupiedHistory h y p c n).chi x) = y := by
  constructor
  · change density (fun j => clockAmplitude (-wellSlope y) h (matterRate y) n * p j) = _
    rw [density_mul, hp, mul_one, clock_norm _ _ _ _ band, Complex.normSq_ofReal,
      Real.mul_self_sqrt (neg_nonneg.mpr hw)]
  · change density (fun j => ((Real.sqrt y : ℝ) : ℂ) * c j) = _
    rw [density_mul, hc, mul_one, Complex.normSq_ofReal, Real.mul_self_sqrt hy]

/-- A genuine orbit of the complete centered step on any finite C19
geometry. The χ force vanishes through its own native field equation. -/
theorem occupied_advance {S : Type} [Fintype S] (g : C19Lattice S)
    (h y : ℝ) (p c : C3) (hp : density p = 1) (hc : density c = 1)
    (hy : 0 ≤ y) (hw : wellSlope y ≤ 0)
    (band : phaseCos h (matterRate y)^2 ≤ 1) (n : ℕ) :
    advance h (c19Bond g) (occupiedHistory h y p c n) (occupiedHistory h y p c (n+1)) =
      occupiedHistory h y p c (n+2) := by
  have dp : density (fun j => clockAmplitude (-wellSlope y) h (matterRate y) (n+1) * p j) =
      -wellSlope y := by
    rw [density_mul, hp, mul_one, clock_norm _ _ _ _ band, Complex.normSq_ofReal,
      Real.mul_self_sqrt (neg_nonneg.mpr hw)]
  have dc : density (c3ScaleReal (Real.sqrt y) c) = y := by
    change density (fun j => ((Real.sqrt y : ℝ) : ℂ) * c j) = _
    rw [density_mul, hc, mul_one, Complex.normSq_ofReal, Real.mul_self_sqrt hy]
  unfold advance occupiedHistory
  rw [homogeneous_acceleration, dp, dc]
  apply congrArg₂ State.mk
  · funext x j
    simp only [homogeneous, c3ScaleReal]
    rw [clock_recurrence _ _ _ _ band]
    simp only [matterRate, sub_eq_add_neg]
    push_cast
    ring
  · funext x j
    simp only [homogeneous, c3ScaleReal, add_neg_cancel, neg_zero, Complex.ofReal_zero,
      zero_mul, mul_zero, add_zero]
    ring

private theorem wellSlope_normalized (y : ℝ) :
    wellSlope y = -1083 * (1-y/361)^5 := by
  unfold wellSlope substrateRadialWellFirstVariation
  ring

theorem stationary_chi_bounds (y : ℝ) (h : y ∈ Set.Icc 0 361) :
    wellSlope y ≤ 0 ∧ 0 ≤ matterRate y ∧ matterRate y ≤ 1083 := by
  rw [matterRate, wellSlope_normalized]
  have hlo : 0 ≤ 1-y/361 := by linarith [h.2]
  have hhi : 1-y/361 ≤ 1 := by linarith [h.1]
  have hpow := pow_le_pow_of_le_one hlo hhi (show 1 ≤ 5 by decide)
  have hnonneg := pow_nonneg hlo 5
  rw [pow_one] at hpow
  refine ⟨by nlinarith, by nlinarith [h.1], by nlinarith [h.1]⟩

/-- Both choices have positive χ radius and positive occupied density.
The squared Ψ coefficient changes as the background is changed. -/
theorem occupied_rate_varies :
    matterRate (361/2) = 6859/32 ∧ matterRate (361/4) = 355585/1024 := by
  norm_num [matterRate, wellSlope_normalized]

/-- The rest coefficient is bounded by √3 times the vacuum gap in the same
native time units. It is an oscillator coefficient on this family. -/
theorem stationary_chi_ratio_bound (y : ℝ) (hy : y ∈ Set.Icc 0 361) :
    (Real.sqrt (matterRate y) / 19)^2 ≤ 3 := by
  obtain ⟨_, hlo, hhi⟩ := stationary_chi_bounds y hy
  rw [div_pow, Real.sq_sqrt hlo]
  norm_num
  linarith

theorem occupied_at_native_step {S : Type} [Fintype S] (g : C19Lattice S)
    (y : ℝ) (hy : y ∈ Set.Icc 0 361) (p c : C3)
    (hp : density p = 1) (hc : density c = 1) (n : ℕ) :
    advance (1/19) (c19Bond g)
      (occupiedHistory (1/19) y p c n) (occupiedHistory (1/19) y p c (n+1)) =
      occupiedHistory (1/19) y p c (n+2) := by
  obtain ⟨hw, hlo, hhi⟩ := stationary_chi_bounds y hy
  apply occupied_advance g _ _ _ _ hp hc hy.1 hw
  have le : phaseCos (1/19) (matterRate y) ≤ 1 := by
    unfold phaseCos
    norm_num
    linarith
  have ge : -1 ≤ phaseCos (1/19) (matterRate y) := by
    unfold phaseCos
    norm_num
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤
    1 + phaseCos (1/19) (matterRate y) by linarith)]

/-- Exact force variation along any homogeneous Ψ direction orthogonal
in the native real kinetic metric. At first order it sees the same Ψ
coefficient, and the χ response begins at quadratic order. -/
theorem transverse_force_along_line {S E : Type} [Fintype S] [Fintype E]
    (bond : E → Bond S) (p c v : C3) (hv : c3RealPair p v = 0)
    (e : ℝ) (x : S) (j : Fin 3) :
    let base := acceleration (homogeneous p c) bond
    let perturbed := acceleration (homogeneous (c3Line p v e) c) bond
    perturbed.psi x j - base.psi x j =
      -(e : ℂ) * ((density c + density p : ℝ) : ℂ) * v j -
        ((e^2 * density v : ℝ) : ℂ) * c3Line p v e j ∧
    perturbed.chi x j - base.chi x j = -((e^2 * density v : ℝ) : ℂ) * c j := by
  have d : density (c3Line p v e) = density p + e^2 * density v := by
    have hd := density_quadratic_line_exact p v c3Zero e
    rw [hv] at hd
    simpa [c3Line, c3QuadraticLine, c3Zero, c3RealPair, density] using hd
  dsimp only
  rw [homogeneous_acceleration, homogeneous_acceleration, d]
  constructor <;> simp [homogeneous, c3ScaleReal, c3Line, c3Add] <;> ring

/-- The Ψ stiffness at a nonzero homogeneous static vacuum is exactly
χ₀². Its uniform linear rest equation therefore has one positive
frequency, independently of the native polarization. -/
theorem static_matter_stiffness {S E : Type} [Fintype S] [Nonempty S] [Fintype E]
    (bond : E → Bond S) (p c : C3)
    (h : acceleration (homogeneous p c) bond = homogeneous 0 0) (hc : c ≠ 0) :
    density c + density p = 19^2 := by
  obtain ⟨rfl, hy⟩ := (homogeneous_static_iff bond p c).mp h
  rw [hy.resolve_left hc]
  norm_num [density]

end
end LeanMuon
