module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.Example41

/-!
# Numerical Example 4.2: Unbounded Delays, Unbounded Activations, and Singular Irreducible `𝓜⁺`

Formalization of Section 4, Example 4.2 (`\label{fig:modelacaox}`, lines 808–888) of
`arXiv:2502.11016v1`:

1. Unbounded sublinear activation `actMaxTanhLinear u = max (Real.tanh |u|) (u - 1 / 10)`: proof
   that it is unbounded above (`not_bddAbove_range_actMaxTanhLinear`) yet satisfies `(H6*)` with
   `L = 1` (`isH6StarActivation_actMaxTanhLinear`).
2. Construction of the `3`-neuron, `2`-channel non-autonomous Hopfield system `ex42System` with
   unbounded delays `⌊m / 3⌋` and `⌊m / 4⌋`, infinite distributed delays, and unbounded
   activations `actMaxTanhLinear`.
3. Complete verification of hypotheses `(H1)`–`(H5)` and `(H6*)` (`F = G = 1`), exact evaluation
   of the worst-case comparison matrix `ex42System.mPlus ex42F ex42G`, and proofs that it is a
   singular permutation-irreducible M-matrix (`ex42System_mPlus_isSingularMMatrix`,
   `ex42System_mPlus_isPermIrreducible`).
4. Global attractivity theorem `ex42System_tendsto_solution_zero`: for every initial time `σ : ℕ`
   and bounded initial history `ψ : PastHistory 3`, `ex42System.solution σ ψ (m : ℤ) → 0` as
   `m → ∞`.

## Main declarations

* `actMaxTanhLinear`, `not_bddAbove_range_actMaxTanhLinear`,
  `isH6StarActivation_actMaxTanhLinear`
* `ex42System`, `ex42F`, `ex42G`, `ex42System_satisfiesH1`, `ex42System_satisfiesH2`,
  `ex42System_satisfiesH3`, `ex42System_satisfiesH4`, `ex42System_satisfiesH5`,
  `ex42System_satisfiesH6Star`
* `ex42System_mPlus_eq`, `ex42System_mPlus_isSingularMMatrix`,
  `ex42System_mPlus_isPermIrreducible`, `ex42System_tendsto_solution_zero`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 4, Example 4.2 (lines 808–888).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix Topology

section Example42

/-- Unbounded activation function `u ↦ max (Real.tanh |u|) (u - 1 / 10)` from Example 4.2. -/
noncomputable def actMaxTanhLinear (u : ℝ) : ℝ := max (Real.tanh |u|) (u - 1 / 10)

/-- `actMaxTanhLinear` is unbounded above on `ℝ`. -/
theorem not_bddAbove_range_actMaxTanhLinear : ¬ BddAbove (Set.range actMaxTanhLinear) := by
  rintro ⟨B, hB⟩
  have hle : max B 0 + 1 - 1 / 10 ≤ B :=
    (le_max_right _ _).trans (hB ⟨max B 0 + 1, rfl⟩)
  linarith [le_max_left B 0, le_max_right B 0]

/-- `actMaxTanhLinear` satisfies `(H6*)` with constant `L = 1`. -/
theorem isH6StarActivation_actMaxTanhLinear : IsH6StarActivation actMaxTanhLinear 1 := by
  rw [isH6StarActivation_iff]
  have hth := isH6Activation_tanh.isH6StarActivation
  rw [isH6StarActivation_iff] at hth
  have hcont : Continuous actMaxTanhLinear :=
    (hth.1.comp continuous_abs).max (continuous_id.sub continuous_const)
  refine ⟨hcont, zero_lt_one, fun u hu0 ↦ ?_⟩
  rw [one_mul]
  have htanh_nonneg : 0 ≤ Real.tanh |u| := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (abs_nonneg u)) (Real.cosh_pos _).le
  have hnonneg : 0 ≤ actMaxTanhLinear u := htanh_nonneg.trans (le_max_left _ _)
  rw [abs_of_nonneg hnonneg]
  refine max_lt ?_ ?_
  · have habs_ne : |u| ≠ 0 := abs_ne_zero.mpr hu0
    have hlt := hth.2.2 |u| habs_ne
    rw [one_mul, abs_abs, abs_of_nonneg htanh_nonneg] at hlt
    exact hlt
  · linarith [le_abs_self u]

/-- Non-autonomous `3`-neuron, `2`-channel Hopfield neural network from Example 4.2. -/
noncomputable def ex42System : DiscreteHopfieldSystem 3 2 where
  a
    | 0, m => (2 / 3) * Real.cos (Real.pi * m)
    | 1, m => (1 / 3) * Real.sin ((Real.pi / 2) * m)
    | 2, m => (2 / 3) * Real.sin ((Real.pi / 2) * m)
  abs_a_lt_one i m := by
    fin_cases i
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith [Real.abs_cos_le_one (Real.pi * m)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      linarith [Real.abs_sin_le_one ((Real.pi / 2) * m)]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith [Real.abs_sin_le_one ((Real.pi / 2) * m)]
  ν
    | 0, _ => 1
    | 1, _ => 3
    | 2, _ => 4
  b
    | 0, 1, 0, _ => 1 / 9
    | 0, 1, 1, m => (1 / 9) * Real.cos (Real.pi * m)
    | 1, 0, 0, m => (1 / 9) * Real.sin ((Real.pi / 2) * m)
    | 1, 2, 0, _ => 1 / 4
    | 2, 1, 0, m => (1 / 12) * Real.cos (Real.pi * m)
    | _, _, _, _ => 0
  τ
    | 0, 1, 0, _ => 0
    | 0, 1, 1, m => ⌊(m : ℝ) / 3⌋.toNat
    | 1, 0, 0, _ => 1
    | 1, 2, 0, _ => 5
    | 2, 1, 0, m => ⌊(m : ℝ) / 4⌋.toNat
    | _, _, _, _ => 0
  c
    | 0, 1, _ => 1 / 9
    | 1, 0, _ => 2 / 9
    | 1, 2, _ => 1 / 12
    | 2, 1, m => (1 / 4) * Real.sin ((Real.pi / 2) * m)
    | _, _, _ => 0
  ζ _ _ l := (1 / 2 : ℝ) ^ (l + 1)
  f
    | 0, 1, 0, u => Real.arctan u
    | 0, 1, 1, u => actMaxTanhLinear u
    | 1, 0, 0, u => actMaxTanhLinear u
    | _, _, _, u => Real.tanh u
  g _ _ u := Real.tanh u
  extInput
    | 0, m => 1 / ((m : ℝ) + 1) ^ 2
    | 1, m => (1 / 2 : ℝ) ^ m
    | 2, m => 1 / ((m : ℝ) + 1) ^ 3

/-- Discrete-delay sublinear constants `F_{ijp} = 1` for Example 4.2. -/
def ex42F : Fin 3 → Fin 3 → Fin 2 → ℝ := fun _ _ _ ↦ 1

/-- Distributed-delay sublinear constants `G_{ij} = 1` for Example 4.2. -/
def ex42G : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1

private lemma iSup_abs_cos_pi_mul_nat :
    (⨆ m : ℕ, |Real.cos (Real.pi * m)|) = 1 := by
  refine le_antisymm (ciSup_le fun m ↦ Real.abs_cos_le_one _) ?_
  have h0 : |Real.cos (Real.pi * ((0 : ℕ) : ℝ))| = 1 := by simp
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ |Real.cos (Real.pi * m)|) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_cos_le_one (Real.pi * m)⟩
  rw [← h0]
  exact le_ciSup hbdd 0

private lemma iSup_abs_sin_half_pi_mul_nat :
    (⨆ m : ℕ, |Real.sin ((Real.pi / 2) * m)|) = 1 := by
  refine le_antisymm (ciSup_le fun m ↦ Real.abs_sin_le_one _) ?_
  have h1 : |Real.sin ((Real.pi / 2) * ((1 : ℕ) : ℝ))| = 1 := by simp
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ |Real.sin ((Real.pi / 2) * m)|) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_sin_le_one ((Real.pi / 2) * m)⟩
  rw [← h1]
  exact le_ciSup hbdd 1

private lemma iSup_const_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℕ → ℝ) (hu : BddAbove (Set.range u)) :
    (⨆ m : ℕ, c * u m) = c * ⨆ m : ℕ, u m := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · rcases hu with ⟨B, hB⟩
    have hbdd_mul : BddAbove (Set.range fun m : ℕ ↦ c * u m) :=
      ⟨c * B, by rintro _ ⟨m, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ⟨m, rfl⟩) hc⟩
    refine le_antisymm (ciSup_le fun m ↦ mul_le_mul_of_nonneg_left (le_ciSup ⟨B, hB⟩ m) hc) ?_
    have h1 : (⨆ m : ℕ, u m) ≤ (⨆ m : ℕ, c * u m) / c :=
      ciSup_le fun m ↦ (le_div_iff₀' hpos).mpr (le_ciSup hbdd_mul m)
    exact (le_div_iff₀' hpos).mp h1

/-- `ex42System` satisfies `(H1)`. -/
theorem ex42System_satisfiesH1 : ex42System.SatisfiesH1 := by
  rw [DiscreteHopfieldSystem.satisfiesH1_iff]
  intro i
  rw [DiscreteHopfieldSystem.aSup_def]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have heq : (fun m : ℕ ↦ |ex42System.a 0 m|) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex42System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _
      ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_cos_le_one _⟩, iSup_abs_cos_pi_mul_nat]
    norm_num
  · have heq : (fun m : ℕ ↦ |ex42System.a 1 m|) =
        fun m : ℕ ↦ (1 / 3 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex42System, abs_mul]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _
      ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_sin_le_one _⟩, iSup_abs_sin_half_pi_mul_nat]
    norm_num
  · have heq : (fun m : ℕ ↦ |ex42System.a 2 m|) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex42System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _
      ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_sin_le_one _⟩, iSup_abs_sin_half_pi_mul_nat]
    norm_num

private lemma tendsto_sub_floor_div_nat {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun m : ℕ ↦ (m : ℤ) - (⌊(m : ℝ) / (d : ℝ)⌋.toNat : ℤ)) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨(d * (B + 1)).toNat, fun m hm ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfl_nonneg : 0 ≤ ⌊(m : ℝ) / (d : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_le : (⌊(m : ℝ) / (d : ℝ)⌋ : ℝ) ≤ (m : ℝ) / (d : ℝ) := Int.floor_le _
  have htoNat_eq : (⌊(m : ℝ) / (d : ℝ)⌋.toNat : ℤ) = ⌊(m : ℝ) / (d : ℝ)⌋ :=
    Int.toNat_of_nonneg hfl_nonneg
  have hd_mul : (d : ℤ) * ⌊(m : ℝ) / (d : ℝ)⌋ ≤ (m : ℤ) := by
    have : (d : ℝ) * (⌊(m : ℝ) / (d : ℝ)⌋ : ℝ) ≤ (m : ℝ) := (le_div_iff₀' hd_pos).mp hfl_le
    exact_mod_cast this
  have hB : (d : ℤ) * (B + 1) ≤ (m : ℤ) := by
    have h1 : (d : ℤ) * (B + 1) ≤ (((d : ℤ) * (B + 1)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (((d : ℤ) * (B + 1)).toNat : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    omega
  have hge2 : (2 : ℤ) ≤ (d : ℤ) := Int.ofNat_le.mpr hd
  nlinarith

private lemma tendsto_sub_const_ex42 (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (m : ℤ) - (d : ℤ)) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨(B + (d : ℤ)).toNat, fun m hm ↦ by
    have h1 : B + (d : ℤ) ≤ ((B + (d : ℤ)).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((B + (d : ℤ)).toNat : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    omega⟩

/-- `ex42System` satisfies `(H2)`. -/
theorem ex42System_satisfiesH2 : ex42System.SatisfiesH2 := by
  rw [DiscreteHopfieldSystem.satisfiesH2_iff]
  refine ⟨fun i ↦ ?_, fun i j p ↦ ?_⟩
  · fin_cases i <;> exact tendsto_sub_const_ex42 _
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp only [ex42System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact tendsto_sub_const_ex42 _
      | exact tendsto_sub_floor_div_nat (by decide)

/-- `ex42System` satisfies `(H3)`. -/
theorem ex42System_satisfiesH3 : ex42System.SatisfiesH3 := by
  rw [DiscreteHopfieldSystem.satisfiesH3_iff]
  refine ⟨fun i j p ↦ ⟨1, fun m ↦ ?_⟩, fun i j ↦ ⟨1, fun m ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> fin_cases p <;>
      simp only [ex42System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (simp only [abs_zero]; exact zero_le_one)
      | (norm_num; done)
      | (rw [abs_mul, abs_of_pos (by positivity)]
         linarith [Real.abs_cos_le_one (Real.pi * m)])
      | (rw [abs_mul, abs_of_pos (by positivity)]
         linarith [Real.abs_sin_le_one ((Real.pi / 2) * m)])
  · fin_cases i <;> fin_cases j <;>
      simp only [ex42System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | (simp only [abs_zero]; exact zero_le_one)
      | (norm_num; done)
      | (rw [abs_mul, abs_of_pos (by positivity)]
         linarith [Real.abs_sin_le_one ((Real.pi / 2) * m)])

/-- `ex42System` satisfies `(H4)`. -/
theorem ex42System_satisfiesH4 : ex42System.SatisfiesH4 := by
  rw [DiscreteHopfieldSystem.satisfiesH4_iff]
  exact fun _ _ ↦ hasSum_geometric_half_kernel

/-- `ex42System` satisfies `(H5)`. -/
theorem ex42System_satisfiesH5 : ex42System.SatisfiesH5 := by
  rw [DiscreteHopfieldSystem.satisfiesH5_iff]
  intro i
  have hp2 : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine h.congr fun m ↦ ?_; simp [Nat.cast_add]
  have hp3 : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 3 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
    refine h.congr fun m ↦ ?_; simp [Nat.cast_add]
  fin_cases i <;> simp only [ex42System, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact hp2.congr fun m ↦ by rw [abs_of_pos (by positivity)]
  · exact (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr
      fun m ↦ by rw [abs_of_pos (by positivity)]
  · exact hp3.congr fun m ↦ by rw [abs_of_pos (by positivity)]

/-- `ex42System` satisfies `(H6*)` with `ex42F` and `ex42G`. -/
theorem ex42System_satisfiesH6Star : ex42System.SatisfiesH6Star ex42F ex42G := by
  rw [DiscreteHopfieldSystem.satisfiesH6Star_iff]
  have harctan : IsH6StarActivation Real.arctan 1 := by
    rw [isH6StarActivation_iff]
    refine ⟨Real.continuous_arctan, zero_lt_one, fun u hu0 ↦ ?_⟩
    rw [one_mul]
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have h1 : Real.arctan (-u) < -u := Real.arctan_lt_self (neg_pos.mpr hneg)
      have h2 : 0 < Real.arctan (-u) := Real.arctan_pos.mpr (neg_pos.mpr hneg)
      rw [Real.arctan_neg] at h1 h2
      rw [abs_of_neg (by linarith), abs_of_neg hneg]
      linarith
    · rw [abs_of_pos (Real.arctan_pos.mpr hpos), abs_of_pos hpos]
      exact Real.arctan_lt_self hpos
  refine ⟨fun i j p ↦ ?_, fun _ _ ↦ isH6Activation_tanh.isH6StarActivation⟩
  fin_cases i <;> fin_cases j <;> fin_cases p <;>
    simp only [ex42System, ex42F, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | exact harctan
    | exact isH6StarActivation_actMaxTanhLinear
    | exact isH6Activation_tanh.isH6StarActivation

/-- Exact worst-case comparison matrix `𝓜⁺` for Example 4.2 (`arXiv:2502.11016v1`, line 868). -/
theorem ex42System_mPlus_eq :
    ex42System.mPlus ex42F ex42G =
      Matrix.of ![![(1 / 3 : ℝ), -1 / 3, 0], ![-1 / 3, 2 / 3, -1 / 3], ![0, -1 / 3, 1 / 3]] := by
  have hcos_bdd : BddAbove (Set.range fun m : ℕ ↦ |Real.cos (Real.pi * m)|) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_cos_le_one _⟩
  have hsin_bdd : BddAbove (Set.range fun m : ℕ ↦ |Real.sin ((Real.pi / 2) * m)|) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact Real.abs_sin_le_one _⟩
  have ha0 : ex42System.aSup 0 = 2 / 3 := by
    rw [DiscreteHopfieldSystem.aSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.a 0 m|) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex42System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hcos_bdd, iSup_abs_cos_pi_mul_nat]; norm_num
  have ha1 : ex42System.aSup 1 = 1 / 3 := by
    rw [DiscreteHopfieldSystem.aSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.a 1 m|) =
        fun m : ℕ ↦ (1 / 3 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex42System, abs_mul]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hsin_bdd, iSup_abs_sin_half_pi_mul_nat]; norm_num
  have ha2 : ex42System.aSup 2 = 2 / 3 := by
    rw [DiscreteHopfieldSystem.aSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.a 2 m|) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex42System, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hsin_bdd, iSup_abs_sin_half_pi_mul_nat]; norm_num
  have hb010 : ex42System.bSup 0 1 0 = 1 / 9 := by
    rw [DiscreteHopfieldSystem.bSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.b 0 1 0 m|) = fun _ ↦ (1 / 9 : ℝ) := by
      ext; norm_num [ex42System]
    rw [heq, ciSup_const (ι := ℕ) (a := (1 / 9 : ℝ))]
  have hb011 : ex42System.bSup 0 1 1 = 1 / 9 := by
    rw [DiscreteHopfieldSystem.bSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.b 0 1 1 m|) =
        fun m : ℕ ↦ (1 / 9 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex42System, abs_mul]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hcos_bdd, iSup_abs_cos_pi_mul_nat]; norm_num
  have hb100 : ex42System.bSup 1 0 0 = 1 / 9 := by
    rw [DiscreteHopfieldSystem.bSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.b 1 0 0 m|) =
        fun m : ℕ ↦ (1 / 9 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex42System, abs_mul]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hsin_bdd, iSup_abs_sin_half_pi_mul_nat]; norm_num
  have hb120 : ex42System.bSup 1 2 0 = 1 / 4 := by
    rw [DiscreteHopfieldSystem.bSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.b 1 2 0 m|) = fun _ ↦ (1 / 4 : ℝ) := by
      ext; norm_num [ex42System]
    rw [heq, ciSup_const (ι := ℕ) (a := (1 / 4 : ℝ))]
  have hb210 : ex42System.bSup 2 1 0 = 1 / 12 := by
    rw [DiscreteHopfieldSystem.bSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.b 2 1 0 m|) =
        fun m : ℕ ↦ (1 / 12 : ℝ) * |Real.cos (Real.pi * m)| := by
      ext m; simp [ex42System, abs_mul]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hcos_bdd, iSup_abs_cos_pi_mul_nat]; norm_num
  have hc01 : ex42System.cSup 0 1 = 1 / 9 := by
    rw [DiscreteHopfieldSystem.cSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.c 0 1 m|) = fun _ ↦ (1 / 9 : ℝ) := by
      ext; norm_num [ex42System]
    rw [heq, ciSup_const (ι := ℕ) (a := (1 / 9 : ℝ))]
  have hc10 : ex42System.cSup 1 0 = 2 / 9 := by
    rw [DiscreteHopfieldSystem.cSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.c 1 0 m|) = fun _ ↦ (2 / 9 : ℝ) := by
      ext; norm_num [ex42System]
    rw [heq, ciSup_const (ι := ℕ) (a := (2 / 9 : ℝ))]
  have hc12 : ex42System.cSup 1 2 = 1 / 12 := by
    rw [DiscreteHopfieldSystem.cSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.c 1 2 m|) = fun _ ↦ (1 / 12 : ℝ) := by
      ext; norm_num [ex42System]
    rw [heq, ciSup_const (ι := ℕ) (a := (1 / 12 : ℝ))]
  have hc21 : ex42System.cSup 2 1 = 1 / 4 := by
    rw [DiscreteHopfieldSystem.cSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.c 2 1 m|) =
        fun m : ℕ ↦ (1 / 4 : ℝ) * |Real.sin ((Real.pi / 2) * m)| := by
      ext m; simp [ex42System, abs_mul]
    rw [heq, iSup_const_mul_nonneg (by norm_num) _ hsin_bdd, iSup_abs_sin_half_pi_mul_nat]; norm_num
  have hb0 (i j : Fin 3) (p : Fin 2) (h : ∀ m, ex42System.b i j p m = 0) :
      ex42System.bSup i j p = 0 := by
    rw [DiscreteHopfieldSystem.bSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.b i j p m|) = fun _ ↦ 0 := by ext m; simp [h m]
    rw [heq, ciSup_const (ι := ℕ) (a := (0 : ℝ))]
  have hc0 (i j : Fin 3) (h : ∀ m, ex42System.c i j m = 0) :
      ex42System.cSup i j = 0 := by
    rw [DiscreteHopfieldSystem.cSup_def]
    have heq : (fun m : ℕ ↦ |ex42System.c i j m|) = fun _ ↦ 0 := by ext m; simp [h m]
    rw [heq, ciSup_const (ι := ℕ) (a := (0 : ℝ))]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [DiscreteHopfieldSystem.mPlus_apply, DiscreteHopfieldSystem.dPlus_def,
      Fin.sum_univ_two, Matrix.diagonal_apply, ex42F, ex42G,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [ha0, hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]
    norm_num
  · rw [hb010, hb011, hc01]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb100, hb0 _ _ _ (by intro; rfl), hc10]; norm_num
  · rw [ha1, hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]
    norm_num
  · rw [hb120, hb0 _ _ _ (by intro; rfl), hc12]; norm_num
  · rw [hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]; norm_num
  · rw [hb210, hb0 _ _ _ (by intro; rfl), hc21]; norm_num
  · rw [ha2, hb0 _ _ _ (by intro; rfl), hb0 _ _ _ (by intro; rfl), hc0 _ _ (by intro; rfl)]
    norm_num

/-- `ex42System.mPlus ex42F ex42G` is a singular M-matrix with positive nullvector `(1, 1, 1)`. -/
theorem ex42System_mPlus_isSingularMMatrix :
    (ex42System.mPlus ex42F ex42G).IsSingularMMatrix := by
  rw [ex42System_mPlus_eq]
  have hZ : (Matrix.of
      ![![(1 / 3 : ℝ), -1 / 3, 0], ![-1 / 3, 2 / 3, -1 / 3], ![0, -1 / 3, 1 / 3]]).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  refine hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨![1, 1, 1], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- `ex42System.mPlus ex42F ex42G` is permutation-irreducible. -/
theorem ex42System_mPlus_isPermIrreducible :
    IsPermIrreducible (ex42System.mPlus ex42F ex42G) := by
  rw [ex42System_mPlus_eq, isPermIrreducible_iff_isBlockIrreducible_of_two_le (by norm_num : 2 ≤ 3)]
  refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
  have hcard_lt : s.card < 3 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    fin_cases a
    · have h := hzero 1 (by decide) 0 (by decide); norm_num at h
    · have h := hzero 0 (by decide) 1 (by decide); norm_num at h
    · have h := hzero 1 (by decide) 2 (by decide); norm_num at h
  · have hcompl_card : sᶜ.card = 1 := by simp [Finset.card_compl, h2]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl_card
    have hs_eq : s = ({a} : Finset (Fin 3))ᶜ := by
      have := congrArg compl ha; simpa using this
    subst hs_eq
    fin_cases a
    · have h := hzero 0 (by decide) 1 (by decide); norm_num at h
    · have h := hzero 1 (by decide) 0 (by decide); norm_num at h
    · have h := hzero 2 (by decide) 1 (by decide); norm_num at h

/-- Global attractivity of `(0, 0, 0)` for Example 4.2: for every initial time `σ : ℕ` and bounded
initial history `ψ : PastHistory 3`, `ex42System.solution σ ψ (m : ℤ) → 0` as `m → ∞`. -/
theorem ex42System_tendsto_solution_zero (σ : ℕ) (ψ : PastHistory 3) :
    Tendsto (fun m : ℕ ↦ ex42System.solution σ ψ (m : ℤ)) atTop (𝓝 0) :=
  ex42System.tendsto_solution_zero_of_h6Star_singular_irreducible ex42System_satisfiesH1
    ex42System_satisfiesH2 ex42System_satisfiesH3 ex42System_satisfiesH4 ex42System_satisfiesH5
    ex42System_satisfiesH6Star ex42System_mPlus_isSingularMMatrix
    ex42System_mPlus_isPermIrreducible σ ψ

end Example42

end Papers.arxiv_2502_11016
