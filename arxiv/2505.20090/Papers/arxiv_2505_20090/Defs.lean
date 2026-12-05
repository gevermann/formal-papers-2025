module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Model Predictive Funnel Control

Formalizes the foundational objects from Sections 1–3 of `arXiv:2505.20090` under standard Lean
axioms: Euclidean state/input vectors (`StateVec`), Carathéodory ODE solution predicates
(`IsCaratheodorySolOn`, `IsCaratheodorySolIco`), the high-gain property (`HighGainProperty`,
Definition 1), system class `𝒮` (`InSystemClassS`, Definition 2, with `linearControlSystem`
witness), exact funnel boundaries and feedback (`funnelBoundary`, `IsAdmissibleAlpha`,
`IsAdmissibleNussbaum`, `funnelFeedback`), quadratic stage cost (`stageCost`), outer performance
funnels (`OuterFunnel`, `IsValidOuterFunnel`), feasible funnel sets (`feasibleSet`), and MPFC cost
functional (`mpfcCost`).
-/

namespace Papers.arxiv_2505_20090

open scoped InnerProductSpace
open MeasureTheory Set

public section

/-- State and input vector space `ℝ^m` equipped with the standard Euclidean inner product
`⟨x, y⟩ = xᵀ y` and Euclidean norm `‖x‖ = √⟨x, x⟩` (Section 1, Nomenclature). -/
abbrev StateVec (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Carathéodory solution predicate on a compact interval `[a, b]` for the control system
`ẏ(t) = f(y(t), u(t))` (Section 2, eq. `(1)`), expressed via the equivalent Volterra integral
identity `y(t) = y(a) + ∫ s in a..t, f(y(s), u(s))` for `t ∈ [a, b]`. -/
def IsCaratheodorySolOn {m : ℕ} (f : StateVec m × StateVec m → StateVec m)
    (u : ℝ → StateVec m) (a b : ℝ) (y : ℝ → StateVec m) : Prop :=
  ContinuousOn y (Icc a b) ∧
    (∀ t ∈ Icc a b, IntervalIntegrable (fun s => f (y s, u s)) volume a t) ∧
    (∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, f (y s, u s))

@[simp]
theorem isCaratheodorySolOn_iff {m : ℕ} {f : StateVec m × StateVec m → StateVec m}
    {u : ℝ → StateVec m} {a b : ℝ} {y : ℝ → StateVec m} :
    IsCaratheodorySolOn f u a b y ↔
      ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Icc a b, IntervalIntegrable (fun s => f (y s, u s)) volume a t) ∧
      (∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, f (y s, u s)) := by
  rfl

/-- Carathéodory solution predicate on a half-open interval `[t₀, ω)` (`t₀ < ω`). -/
def IsCaratheodorySolIco {m : ℕ} (f : StateVec m × StateVec m → StateVec m)
    (u : ℝ → StateVec m) (t₀ ω : ℝ) (y : ℝ → StateVec m) : Prop :=
  ∀ b ∈ Ioo t₀ ω, IsCaratheodorySolOn f u t₀ b y

@[simp]
theorem isCaratheodorySolIco_iff {m : ℕ} {f : StateVec m × StateVec m → StateVec m}
    {u : ℝ → StateVec m} {t₀ ω : ℝ} {y : ℝ → StateVec m} :
    IsCaratheodorySolIco f u t₀ ω y ↔ ∀ b ∈ Ioo t₀ ω, IsCaratheodorySolOn f u t₀ b y := by
  rfl

/-- High-gain property for a continuous vector field `f : ℝ^m × ℝ^m → ℝ^m`
(Definition 1, `def:highgainproperty`, following Berger–Ilchmann–Ryan 2021, Def. 1.2):
there exists `ν ∈ (0, 1)` such that for every compact `K ⊂ ℝ^m`,
`sup_{s ∈ ℝ} inf { ⟨v, f(z, -s v)⟩ | z ∈ K, ν ≤ ‖v‖ ≤ 1 } = ∞`. -/
def HighGainProperty {m : ℕ} (f : StateVec m × StateVec m → StateVec m) : Prop :=
  Continuous f ∧
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ K : Set (StateVec m), IsCompact K →
        ∀ M : ℝ, ∃ s : ℝ, ∀ z ∈ K, ∀ v : StateVec m,
          ν ≤ ‖v‖ → ‖v‖ ≤ 1 → M ≤ inner ℝ v (f (z, -(s • v)))

@[simp]
theorem highGainProperty_iff {m : ℕ} {f : StateVec m × StateVec m → StateVec m} :
    HighGainProperty f ↔
      Continuous f ∧
      ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
        ∀ K : Set (StateVec m), IsCompact K →
          ∀ M : ℝ, ∃ s : ℝ, ∀ z ∈ K, ∀ v : StateVec m,
            ν ≤ ‖v‖ → ‖v‖ ≤ 1 → M ≤ inner ℝ v (f (z, -(s • v))) := by
  rfl

/-- System class `𝒮` (Definition 2, `def:systemClassS`): `f` satisfies the high-gain property
(Definition 1) and `f(0, 0) = 0`. -/
def InSystemClassS {m : ℕ} (f : StateVec m × StateVec m → StateVec m) : Prop :=
  HighGainProperty f ∧ f (0, 0) = 0

@[simp]
theorem inSystemClassS_iff {m : ℕ} {f : StateVec m × StateVec m → StateVec m} :
    InSystemClassS f ↔ HighGainProperty f ∧ f (0, 0) = 0 := by
  rfl

/-- Exact finite-time funnel boundary `φ(t; c, T) := c * (T - t)` (Section 3.1, eq. `(3)`). -/
def funnelBoundary (c T t : ℝ) : ℝ := c * (T - t)

@[simp]
theorem funnelBoundary_apply (c T t : ℝ) : funnelBoundary c T t = c * (T - t) := by
  simp [funnelBoundary]

theorem funnelBoundary_zero (c T : ℝ) : funnelBoundary c T 0 = c * T := by
  simp [funnelBoundary]

theorem funnelBoundary_self (c T : ℝ) : funnelBoundary c T T = 0 := by
  simp [funnelBoundary]

/-- Admissibility of the gain bijection `α_c ∈ C([0, 1); [2c, ∞))` (Section 3.1). -/
def IsAdmissibleAlpha (c : ℝ) (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Ico 0 1) ∧ BijOn α (Ico 0 1) (Ici (2 * c))

@[simp]
theorem isAdmissibleAlpha_iff {c : ℝ} {α : ℝ → ℝ} :
    IsAdmissibleAlpha c α ↔ ContinuousOn α (Ico 0 1) ∧ BijOn α (Ico 0 1) (Ici (2 * c)) := by
  rfl

/-- Admissibility of the continuous surjection `N ∈ C(ℝ_{≥ 0}; ℝ)` (Section 3.1). -/
def IsAdmissibleNussbaum (N : ℝ → ℝ) : Prop :=
  ContinuousOn N (Ici 0) ∧ SurjOn N (Ici 0) univ

@[simp]
theorem isAdmissibleNussbaum_iff {N : ℝ → ℝ} :
    IsAdmissibleNussbaum N ↔ ContinuousOn N (Ici 0) ∧ SurjOn N (Ici 0) univ := by
  rfl

/-- Exact funnel feedback control law (Section 3.1, eq. `(4)`, and Section 3.2, eq. `(7c)`):
`u(t) = (N ∘ α_c)(‖y‖² / φ(t; c, T)²) * (y / φ(t; c, T))` for `t < T`, and `0` otherwise. -/
noncomputable def funnelFeedback {m : ℕ} (N α : ℝ → ℝ) (c T t : ℝ)
    (y : StateVec m) : StateVec m :=
  if t < T then
    (N (α (‖y‖ ^ 2 / funnelBoundary c T t ^ 2)) / funnelBoundary c T t) • y
  else
    0

theorem funnelFeedback_apply_of_lt {m : ℕ} (N α : ℝ → ℝ) {c T t : ℝ} (ht : t < T)
    (y : StateVec m) :
    funnelFeedback N α c T t y =
      (N (α (‖y‖ ^ 2 / funnelBoundary c T t ^ 2)) / funnelBoundary c T t) • y := by
  simp [funnelFeedback, ht]

theorem funnelFeedback_apply_of_ge {m : ℕ} (N α : ℝ → ℝ) {c T t : ℝ} (ht : T ≤ t)
    (y : StateVec m) :
    funnelFeedback N α c T t y = 0 := by
  simp [funnelFeedback, not_lt.mpr ht]

/-- Quadratic stage cost `ℓ(y, u) = ⟨y, Q y⟩ + ⟨u, R u⟩` (Section 3.2, eq. `(5)`). -/
noncomputable def stageCost {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ)
    (y u : StateVec m) : ℝ :=
  inner ℝ y (Q.toEuclideanLin y) + inner ℝ u (R.toEuclideanLin u)

theorem stageCost_apply {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ) (y u : StateVec m) :
    stageCost Q R y u = inner ℝ y (Q.toEuclideanLin y) + inner ℝ u (R.toEuclideanLin u) := by
  simp [stageCost]

@[simp]
theorem stageCost_zero {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ) :
    stageCost Q R 0 0 = 0 := by
  simp [stageCost]

/-- Outer performance funnel `ψ` (Section 2, eq. `(2)`): either `none` representing `ψ ≡ ∞`
(unconstrained transient behavior) or `some ψ` representing a finite outer funnel
`ψ : ℝ → ℝ`. -/
abbrev OuterFunnel := Option (ℝ → ℝ)

/-- Validity of an outer performance funnel `ψ`: either `ψ ≡ ∞` (`none`) or
`ψ ∈ C¹(ℝ_{≥ 0}; ℝ)` with `ψ(t) > 0` for all `t ≥ 0` (Section 2, lines 274–276). -/
def IsValidOuterFunnel : OuterFunnel → Prop
  | none => True
  | some ψ => (∀ t : ℝ, 0 ≤ t → DifferentiableWithinAt ℝ ψ (Ici 0) t) ∧
      ContinuousOn (derivWithin ψ (Ici 0)) (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → 0 < ψ t

@[simp]
theorem isValidOuterFunnel_none : IsValidOuterFunnel none := by
  trivial

@[simp]
theorem isValidOuterFunnel_some_iff {ψ : ℝ → ℝ} :
    IsValidOuterFunnel (some ψ) ↔
      (∀ t : ℝ, 0 ≤ t → DifferentiableWithinAt ℝ ψ (Ici 0) t) ∧
      ContinuousOn (derivWithin ψ (Ici 0)) (Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → 0 < ψ t := by
  simp [IsValidOuterFunnel]

/-- Non-strict comparison `r ≤ ψ(t)` against an outer funnel `ψ`. -/
def OuterFunnel.Le : OuterFunnel → ℝ → ℝ → Prop
  | none, _, _ => True
  | some ψ, r, t => r ≤ ψ t

/-- Strict comparison `r < ψ(t)` against an outer funnel `ψ`. -/
def OuterFunnel.Lt : OuterFunnel → ℝ → ℝ → Prop
  | none, _, _ => True
  | some ψ, r, t => r < ψ t

@[simp]
theorem OuterFunnel.le_none (r t : ℝ) : OuterFunnel.Le none r t := trivial

@[simp]
theorem OuterFunnel.le_some (ψ : ℝ → ℝ) (r t : ℝ) :
    OuterFunnel.Le (some ψ) r t ↔ r ≤ ψ t := by
  simp [OuterFunnel.Le]

@[simp]
theorem OuterFunnel.lt_none (r t : ℝ) : OuterFunnel.Lt none r t := trivial

@[simp]
theorem OuterFunnel.lt_some (ψ : ℝ → ℝ) (r t : ℝ) :
    OuterFunnel.Lt (some ψ) r t ↔ r < ψ t := by
  simp [OuterFunnel.Lt]

/-- Feasible funnel parameter set `ℱ_H(t, ŷ)` (Section 3.2, eq. `(6)`):
pairs `(c, T) ∈ ℝ_{> 0} × (0, H]` such that `‖ŷ‖ < φ(0; c, T)` and
`φ(τ; c, T) ≤ ψ(t + τ)` for all `τ ∈ [0, T)`. -/
def feasibleSet {m : ℕ} (ψ : OuterFunnel) (H t : ℝ) (y_hat : StateVec m) :
    Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 ≤ H ∧
    ‖y_hat‖ < funnelBoundary p.1 p.2 0 ∧
    ∀ τ ∈ Ico 0 p.2, ψ.Le (funnelBoundary p.1 p.2 τ) (t + τ) }

theorem mem_feasibleSet_iff {m : ℕ} {ψ : OuterFunnel} {H t : ℝ} {y_hat : StateVec m}
    {c T : ℝ} :
    (c, T) ∈ feasibleSet ψ H t y_hat ↔
      0 < c ∧ 0 < T ∧ T ≤ H ∧ ‖y_hat‖ < funnelBoundary c T 0 ∧
        ∀ τ ∈ Ico 0 T, ψ.Le (funnelBoundary c T τ) (t + τ) := by
  simp [feasibleSet]

/-- MPFC cost functional `J_H(ŷ, c, T)` (Section 3.2, eq. `(7a)` and line 351):
`∫ τ in 0..H, ℓ(y(τ), u(τ)) + c` for `T > 0`, and `c` for `T ≤ 0`. -/
noncomputable def mpfcCost {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ)
    (y u : ℝ → StateVec m) (H c T : ℝ) : ℝ :=
  if T ≤ 0 then c else (∫ τ in (0 : ℝ)..H, stageCost Q R (y τ) (u τ)) + c

theorem mpfcCost_of_le_zero {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ)
    (y u : ℝ → StateVec m) (H c : ℝ) {T : ℝ} (hT : T ≤ 0) :
    mpfcCost Q R y u H c T = c := by
  simp [mpfcCost, hT]

theorem mpfcCost_of_pos {m : ℕ} (Q R : Matrix (Fin m) (Fin m) ℝ)
    (y u : ℝ → StateVec m) (H c : ℝ) {T : ℝ} (hT : 0 < T) :
    mpfcCost Q R y u H c T = (∫ τ in (0 : ℝ)..H, stageCost Q R (y τ) (u τ)) + c := by
  simp [mpfcCost, not_le.mpr hT]

/-- Linear control system `f(y, u) = A y + B u` (Section 2, line 262). -/
noncomputable def linearControlSystem {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (zu : StateVec m × StateVec m) : StateVec m :=
  A.toEuclideanLin zu.1 + B.toEuclideanLin zu.2

/-- Non-vacuity witness for Definition 2 (`InSystemClassS`): any linear system
`ẏ = A y + B u` with positive definite `B` belongs to system class `𝒮`
(Section 2, line 262, citing Berger–Ilchmann–Ryan 2021, Rem. 1.3). -/
theorem inSystemClassS_linearControlSystem {m : ℕ} [NeZero m]
    (A B : Matrix (Fin m) (Fin m) ℝ) (hB : B.PosDef) :
    InSystemClassS (linearControlSystem A B) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold linearControlSystem
    exact Continuous.add
      (A.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst)
      (B.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun K hK M => ?_⟩
    have hK_bdd : ∃ C_K : ℝ, ∀ z ∈ K, ‖z‖ ≤ C_K := by
      rcases (hK.image continuous_norm).bddAbove with ⟨C, hC⟩
      exact ⟨max C 0, fun z hz => le_trans (hC ⟨z, hz, rfl⟩) (le_max_left _ _)⟩
    rcases hK_bdd with ⟨C_K, hCK⟩
    have hpos : ∀ v : StateVec m, v ≠ 0 → 0 < inner ℝ v (B.toEuclideanLin v) := by
      intro v hv
      let x : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm v.ofLp
      have hx : x ≠ 0 := by
        intro h0
        apply hv
        exact PiLp.ext fun i => by
          have := DFunLike.congr_fun h0 i
          simpa [x] using this
      have h := hB.2 hx
      simpa [x, Finsupp.sum_fintype, Matrix.toEuclideanLin,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm] using h
    have hS_comp : IsCompact {v : StateVec m | (1 / 2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 1} := by
      have hcl : IsClosed {v : StateVec m | (1 / 2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 1} :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : StateVec m) 1).of_isClosed_subset hcl
        (fun v hv => by simpa [dist_zero_right] using hv.2)
    have hS_ne : ({v : StateVec m | (1 / 2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 1}).Nonempty := by
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      simp
      norm_num
    rcases hS_comp.exists_isMinOn hS_ne
        (f := fun v : StateVec m => inner ℝ v (B.toEuclideanLin v))
        (Continuous.inner continuous_id
          B.toEuclideanLin.toContinuousLinearMap.continuous).continuousOn with
      ⟨v₀, hv₀, hv₀_min⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hmem : (1 / 2 : ℝ) ≤ ‖v₀‖ := hv₀.1
      rw [h0, norm_zero] at hmem
      linarith
    set μ : ℝ := inner ℝ v₀ (B.toEuclideanLin v₀)
    have hμ_pos : 0 < μ := hpos v₀ hv₀_ne
    set C_A : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖ * max C_K 0
    set s₀ : ℝ := max (M + C_A) 0 / μ
    refine ⟨-s₀, fun z hz v hv_lo hv_hi => ?_⟩
    have hinner_split :
        inner ℝ v (linearControlSystem A B (z, -((-s₀) • v))) =
          inner ℝ v (A.toEuclideanLin z) + s₀ * inner ℝ v (B.toEuclideanLin v) := by
      simp [linearControlSystem, inner_add_right, inner_smul_right]
    have hA_bound : -C_A ≤ inner ℝ v (A.toEuclideanLin z) := by
      have h1 : |inner ℝ v (A.toEuclideanLin z)| ≤ ‖v‖ * ‖A.toEuclideanLin z‖ :=
        abs_real_inner_le_norm v _
      have h2 : ‖A.toEuclideanLin z‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖z‖ :=
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm z
      have hz_le : ‖z‖ ≤ max C_K 0 := le_trans (hCK z hz) (le_max_left _ _)
      have h3 : ‖v‖ * ‖A.toEuclideanLin z‖ ≤ C_A := by
        calc ‖v‖ * ‖A.toEuclideanLin z‖
            ≤ 1 * ‖A.toEuclideanLin z‖ :=
              mul_le_mul_of_nonneg_right hv_hi (norm_nonneg _)
          _ ≤ 1 * (‖A.toEuclideanLin.toContinuousLinearMap‖ * max C_K 0) :=
              mul_le_mul_of_nonneg_left
                (le_trans h2 (mul_le_mul_of_nonneg_left hz_le (norm_nonneg _))) zero_le_one
          _ = C_A := one_mul _
      linarith [(abs_le.mp (le_trans h1 h3)).1]
    have hB_bound : μ ≤ inner ℝ v (B.toEuclideanLin v) := hv₀_min ⟨hv_lo, hv_hi⟩
    have hs_nonneg : 0 ≤ s₀ := div_nonneg (le_max_right _ _) (le_of_lt hμ_pos)
    have hmul : s₀ * μ ≤ s₀ * inner ℝ v (B.toEuclideanLin v) :=
      mul_le_mul_of_nonneg_left hB_bound hs_nonneg
    have hdiv : s₀ * μ = max (M + C_A) 0 := div_mul_cancel₀ _ (ne_of_gt hμ_pos)
    have hmax : M + C_A ≤ max (M + C_A) 0 := le_max_left _ _
    rw [hinner_split]
    linarith
  · simp [linearControlSystem]

end

end Papers.arxiv_2505_20090
