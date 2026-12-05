module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "The Bohr's Phenomenon involving multiple Schwarz functions", arXiv:2504.19133,
   https://arxiv.org/abs/2504.19133, DOI: https://doi.org/10.1016/j.jmaa.2025.129965. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic

/-!
# Higher-Order Schwarz Function Class $\mathcal{B}_m$

Formalization of the higher-order Schwarz class
$$\mathcal{B}_m = \{\omega \in \mathcal{B} :
  \omega(0) = \omega'(0) = \dots = \omega^{(m-1)}(0) = 0 \text{ and } \omega^{(m)}(0) \ne 0\}$$
on the open unit disk $\mathbb{D} = B(0, 1) \subset \mathbb{C}$ for `arXiv:2504.19133`
(*The Bohr's Phenomenon involving multiple Schwarz functions*, V. Allu, R. Biswas, R. Mandal),
together with its higher-order Schwarz lemma estimates, bridge to `Complex.IsSchwarzMap`, and
both monomial and non-monomial Blaschke product witnesses.

## Main declarations

- `Papers.arxiv_2504_19133.IsSchwarzOrder`: the higher-order Schwarz class $\mathcal{B}_m$ on
  `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2504_19133.IsSchwarzOrder.norm_le_pow`,
  `Papers.arxiv_2504_19133.IsSchwarzOrder.mapsTo_ball`,
  `Papers.arxiv_2504_19133.IsSchwarzOrder.isSchwarzMap`: higher-order Schwarz bound
  `‖ω z‖ ≤ ‖z‖ ^ m`, unit-disk self-map property, and inclusion into `Complex.IsSchwarzMap` for
  `1 ≤ m`.
- `Papers.arxiv_2504_19133.isSchwarzOrder_monomial`,
  `Papers.arxiv_2504_19133.isSchwarzOrder_id`,
  `Papers.arxiv_2504_19133.schwarzBlaschke`,
  `Papers.arxiv_2504_19133.isSchwarzOrder_schwarzBlaschke`,
  `Papers.arxiv_2504_19133.not_eqOn_schwarzBlaschke_const_mul_pow`,
  `Papers.arxiv_2504_19133.not_exists_const_mul_pow_eqOn_schwarzBlaschke`: monomial and
  genuinely non-monomial Blaschke witnesses in $\mathcal{B}_m$.
- `Papers.arxiv_2504_19133.not_isSchwarzOrder_zero`,
  `Papers.arxiv_2504_19133.not_isSchwarzOrder_monomial_succ`: negative non-tautology and
  exact-order witnesses.

## Source correspondence

Corresponds to `P10_Allu-Biswas-Mandal.tex` (Section 1, lines
104–106):
- Notation $\mathcal{B}_m$: `Papers.arxiv_2504_19133.IsSchwarzOrder`,
  `Papers.arxiv_2504_19133.isSchwarzOrder_def`,
  `Papers.arxiv_2504_19133.isSchwarzOrder_iff`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2504_19133

/-! ### Higher-order Schwarz class $\mathcal{B}_m$ -/

/-- The higher-order Schwarz class $\mathcal{B}_m$ on `Metric.ball (0 : ℂ) 1`: disk Schur
functions `ω ∈ IsDiskSchur` satisfying `iteratedDeriv j ω 0 = 0` for all `j < m` and
`iteratedDeriv m ω 0 ≠ 0`. -/
def IsSchwarzOrder (m : ℕ) (ω : ℂ → ℂ) : Prop :=
  IsDiskSchur ω ∧ (∀ j < m, iteratedDeriv j ω 0 = 0) ∧ iteratedDeriv m ω 0 ≠ 0

/-- Explicit formula for `Papers.arxiv_2504_19133.IsSchwarzOrder`. -/
theorem isSchwarzOrder_def (m : ℕ) (ω : ℂ → ℂ) :
    IsSchwarzOrder m ω ↔
      IsDiskSchur ω ∧ (∀ j < m, iteratedDeriv j ω 0 = 0) ∧ iteratedDeriv m ω 0 ≠ 0 := by rfl

/-- Definitional characterization of `Papers.arxiv_2504_19133.IsSchwarzOrder`. -/
@[simp, grind =]
theorem isSchwarzOrder_iff {m : ℕ} {ω : ℂ → ℂ} :
    IsSchwarzOrder m ω ↔
      IsDiskSchur ω ∧ (∀ j < m, iteratedDeriv j ω 0 = 0) ∧ iteratedDeriv m ω 0 ≠ 0 := by rfl

/-- Every function in `IsSchwarzOrder m` belongs to `Complex.IsDiskSchur`. -/
theorem IsSchwarzOrder.isDiskSchur {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) :
    IsDiskSchur ω := hω.1

/-- Every function in `IsSchwarzOrder m` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzOrder.differentiableOn {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) :
    DifferentiableOn ℂ ω (Metric.ball 0 1) := hω.isDiskSchur.differentiableOn

/-- Every function in `IsSchwarzOrder m` has norm at most `1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzOrder.norm_le_one {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ω z‖ ≤ 1 := hω.isDiskSchur.norm_le_one hz

/-- For `ω` in `IsSchwarzOrder m`, all derivatives at `0` of order `j < m` vanish. -/
theorem IsSchwarzOrder.iteratedDeriv_zero_eq_zero {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω)
    {j : ℕ} (hj : j < m) : iteratedDeriv j ω 0 = 0 := hω.2.1 j hj

/-- For `ω` in `IsSchwarzOrder m`, the `m`-th derivative at `0` is nonzero. -/
theorem IsSchwarzOrder.iteratedDeriv_zero_ne_zero {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) :
    iteratedDeriv m ω 0 ≠ 0 := hω.2.2

/-- Membership in `IsSchwarzOrder m` depends only on the restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzOrder.congr {m : ℕ} {ω₁ ω₂ : ℂ → ℂ} (hω : IsSchwarzOrder m ω₁)
    (h : Set.EqOn ω₁ ω₂ (Metric.ball 0 1)) : IsSchwarzOrder m ω₂ := by
  have hev : ω₁ =ᶠ[𝓝 (0 : ℂ)] ω₂ :=
    h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  exact ⟨hω.isDiskSchur.congr h,
    fun j hj ↦ (hev.iteratedDeriv_eq j).symm.trans (hω.iteratedDeriv_zero_eq_zero hj),
    fun h0 ↦ hω.iteratedDeriv_zero_ne_zero ((hev.iteratedDeriv_eq m).trans h0)⟩

/-- Every function in `IsSchwarzOrder m` with `1 ≤ m` fixes the origin. -/
theorem IsSchwarzOrder.map_zero {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) (hm : 1 ≤ m) :
    ω 0 = 0 := by
  simpa [iteratedDeriv_zero] using hω.iteratedDeriv_zero_eq_zero (by omega : 0 < m)

/-- Higher-order Schwarz lemma for `IsSchwarzOrder m`: `‖ω z‖ ≤ ‖z‖ ^ m` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzOrder.norm_le_pow {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ω z‖ ≤ ‖z‖ ^ m :=
  hω.isDiskSchur.norm_le_pow_of_iteratedDeriv_zero_eq_zero
    (fun _ hj ↦ hω.iteratedDeriv_zero_eq_zero hj) hz

/-- For `1 ≤ m`, every function in `IsSchwarzOrder m` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsSchwarzOrder.mapsTo_ball {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) (hm : 1 ≤ m) :
    Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) :=
  hω.isDiskSchur.mapsTo_ball_of_iteratedDeriv_zero_eq_zero hm
    (fun _ hj ↦ hω.iteratedDeriv_zero_eq_zero hj)

/-- For `1 ≤ m`, every function in `IsSchwarzOrder m` is a Schwarz map in `Complex.IsSchwarzMap`. -/
theorem IsSchwarzOrder.isSchwarzMap {m : ℕ} {ω : ℂ → ℂ} (hω : IsSchwarzOrder m ω) (hm : 1 ≤ m) :
    IsSchwarzMap ω :=
  isSchwarzMap_iff.mpr ⟨hω.differentiableOn, hω.mapsTo_ball hm, hω.map_zero hm⟩

/-! ### Monomial, non-monomial Blaschke, and negative witnesses -/

/-- The monomial `fun z ↦ z ^ m` belongs to `IsSchwarzOrder m` for every `m : ℕ`. -/
theorem isSchwarzOrder_monomial (m : ℕ) : IsSchwarzOrder m (fun z : ℂ ↦ z ^ m) := by
  refine ⟨isDiskSchur_monomial m, fun j hj ↦ ?_, ?_⟩
  · have hjm : j ≠ m := by omega
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (fun h ↦ absurd h hjm), Nat.cast_zero]
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

/-- The identity map belongs to `IsSchwarzOrder 1`. -/
theorem isSchwarzOrder_id : IsSchwarzOrder 1 id :=
  (isSchwarzOrder_monomial 1).congr fun z _ ↦ pow_one z

/-- Higher-order Blaschke product $B_{m,a}(z) = z^m \frac{a + z}{1 + az}$ of exact vanishing
order `m` at the origin for `a ∈ (0, 1)`. -/
noncomputable def schwarzBlaschke (m : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  z ^ m * diskMoebiusAdd a z

/-- Explicit function-level formula for `Papers.arxiv_2504_19133.schwarzBlaschke`. -/
theorem schwarzBlaschke_def (m : ℕ) (a : ℝ) :
    schwarzBlaschke m a = fun z : ℂ ↦ z ^ m * diskMoebiusAdd a z := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2504_19133.schwarzBlaschke`. -/
@[simp, grind =]
theorem schwarzBlaschke_apply (m : ℕ) (a : ℝ) (z : ℂ) :
    schwarzBlaschke m a z = z ^ m * diskMoebiusAdd a z := by rfl

/-- For every `m : ℕ` and `a ∈ (0, 1)`, `schwarzBlaschke m a` belongs to `IsSchwarzOrder m`. -/
theorem isSchwarzOrder_schwarzBlaschke {m : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsSchwarzOrder m (schwarzBlaschke m a) := by
  have ha_Icc : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2.le⟩
  have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hschur : IsDiskSchur (schwarzBlaschke m a) :=
    (isDiskSchur_monomial m).mul (isDiskSchur_diskMoebiusAdd ha_Icc)
  let c : ℕ → ℂ := fun n ↦
    if n < m then 0
    else if n = m then (a : ℂ)
    else ((1 - a ^ 2 : ℝ) : ℂ) * (-(a : ℂ)) ^ (n - m - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ n) (schwarzBlaschke m a z) := fun z hz ↦ by
    rw [schwarzBlaschke_apply]
    refine (hasSum_nat_add_iff' m).mp ?_
    have hinit : ∑ i ∈ Finset.range m, c i * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [c, Finset.mem_range.mp hi]
    rw [hinit, sub_zero]
    refine ((hasSum_diskMoebiusAdd ha_Ioo hz).mul_left (z ^ m)).congr_fun fun k ↦ ?_
    have hnotlt : ¬ k + m < m := by omega
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [c, mul_comm]
    · have hnem : k + m ≠ m := by omega
      simp only [c, hnotlt, ↓reduceIte, hnem, hk0, Nat.add_sub_cancel, pow_add]
      ring
  refine ⟨hschur, fun j hj ↦ ?_, ?_⟩
  · have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum j
    simp only [c, hj, ↓reduceIte, taylorCoeffZero_def, div_eq_zero_iff] at htc
    exact htc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  · have htc := taylorCoeffZero_eq_of_hasSum_on_ball hsum m
    simp only [c, lt_irrefl, ↓reduceIte, taylorCoeffZero_def] at htc
    intro hm0
    rw [hm0, zero_div] at htc
    exact (Complex.ofReal_ne_zero.mpr ha.1.ne') htc.symm

/-- For `a ∈ (0, 1)` and every `c : ℂ`, `schwarzBlaschke m a` does not agree on
`Metric.ball (0 : ℂ) 1` with the scaled monomial `fun z ↦ c * z ^ m`. -/
theorem not_eqOn_schwarzBlaschke_const_mul_pow {m : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (c : ℂ) : ¬ Set.EqOn (schwarzBlaschke m a) (fun z : ℂ ↦ c * z ^ m) (Metric.ball 0 1) := by
  intro heq
  have h1_mem : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; norm_num
  have h2_mem : ((-1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; norm_num
  have h1_pow : (((1 / 2 : ℝ) : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (Complex.ofReal_ne_zero.mpr (by norm_num))
  have h2_pow : (((-1 / 2 : ℝ) : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (Complex.ofReal_ne_zero.mpr (by norm_num))
  have heq1 : diskMoebiusAdd a ((1 / 2 : ℝ) : ℂ) = c := by
    have h := heq h1_mem
    simp only [schwarzBlaschke_apply] at h
    exact mul_left_cancel₀ h1_pow (by linear_combination h)
  have heq2 : diskMoebiusAdd a ((-1 / 2 : ℝ) : ℂ) = c := by
    have h := heq h2_mem
    simp only [schwarzBlaschke_apply] at h
    exact mul_left_cancel₀ h2_pow (by linear_combination h)
  have hmoeb : diskMoebiusAdd a ((1 / 2 : ℝ) : ℂ) = diskMoebiusAdd a ((-1 / 2 : ℝ) : ℂ) :=
    heq1.trans heq2.symm
  have hd1 : (1 + a * (1 / 2) : ℝ) ≠ 0 := by linarith [ha.1]
  have hd2 : (1 + a * (-1 / 2) : ℝ) ≠ 0 := by linarith [ha.2]
  have hreal : (a + 1 / 2) / (1 + a * (1 / 2)) = (a + -1 / 2) / (1 + a * (-1 / 2)) := by
    have hcast1 : diskMoebiusAdd a ((1 / 2 : ℝ) : ℂ) =
        (((a + 1 / 2) / (1 + a * (1 / 2)) : ℝ) : ℂ) := by
      rw [diskMoebiusAdd_apply]; push_cast; rfl
    have hcast2 : diskMoebiusAdd a ((-1 / 2 : ℝ) : ℂ) =
        (((a + -1 / 2) / (1 + a * (-1 / 2)) : ℝ) : ℂ) := by
      rw [diskMoebiusAdd_apply]; push_cast; rfl
    exact Complex.ofReal_injective (hcast1.symm.trans (hmoeb.trans hcast2))
  rw [div_eq_div_iff hd1 hd2] at hreal
  nlinarith [ha.1, ha.2]

/-- For `a ∈ (0, 1)`, `schwarzBlaschke m a` does not coincide on `Metric.ball (0 : ℂ) 1` with any
constant multiple of `fun z ↦ z ^ m`. -/
theorem not_exists_const_mul_pow_eqOn_schwarzBlaschke {m : ℕ} {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ c : ℂ, Set.EqOn (schwarzBlaschke m a) (fun z : ℂ ↦ c * z ^ m) (Metric.ball 0 1) := by
  rintro ⟨c, hc⟩
  exact not_eqOn_schwarzBlaschke_const_mul_pow ha c hc

/-- Negative non-tautology witness: the zero function does not belong to `IsSchwarzOrder m`. -/
theorem not_isSchwarzOrder_zero (m : ℕ) : ¬ IsSchwarzOrder m 0 := fun h ↦
  h.iteratedDeriv_zero_ne_zero <| by
    change iteratedDeriv m (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0
    simp

/-- Exact-order negative witness: `fun z ↦ z ^ (m + 1)` vanishes to order `m + 1` at `0` and
therefore does not belong to `IsSchwarzOrder m`. -/
theorem not_isSchwarzOrder_monomial_succ (m : ℕ) :
    ¬ IsSchwarzOrder m (fun z : ℂ ↦ z ^ (m + 1)) := fun h ↦
  h.iteratedDeriv_zero_ne_zero <| by
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (by omega), Nat.cast_zero]

/-- Positive non-vacuity witness for `IsSchwarzOrder m`. -/
theorem exists_isSchwarzOrder (m : ℕ) : ∃ ω : ℂ → ℂ, IsSchwarzOrder m ω :=
  ⟨fun z ↦ z ^ m, isSchwarzOrder_monomial m⟩

/-- Negative non-tautology witness for `IsSchwarzOrder m`. -/
theorem exists_not_isSchwarzOrder (m : ℕ) : ∃ ω : ℂ → ℂ, ¬ IsSchwarzOrder m ω :=
  ⟨0, not_isSchwarzOrder_zero m⟩

end Papers.arxiv_2504_19133
