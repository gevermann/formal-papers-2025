module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feiran Yang, "Improving Efficiency in
   Federated Learning with Optimized Homomorphic Encryption", arXiv:2504.03002,
   https://arxiv.org/abs/2504.03002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03002.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sensitivity Maps and Selective Parameter Encryption (`arXiv:2504.03002`, §3.2.1–3.2.2)

Formalizes Lemma 3.10 (`\label{monotonic_lemma}`, `main.tex:202-210`) and Lemma 3.13
(`\label{selective_enc_lemma}`, `main.tex:233-242`) of Feiran Yang, *Improving Efficiency in
Federated Learning with Optimized Homomorphic Encryption* (`arXiv:2504.03002`).

## Main results

* `Papers.arxiv_2504_03002.monotonic_mapping_counterexample` and
  `Papers.arxiv_2504_03002.monotonic_mapping_negative_risk_counterexample`:
  concrete counterexamples showing that mere monotonicity of `S(w)_j = f(ρ(w)_j)` does not imply
  `S(w)_j ≤ c * ρ(w)_j` for all `c ≥ 1` (Lemma 3.10, `main.tex:202-210`).
* `Papers.arxiv_2504_03002.le_mul_for_all_ge_one_iff` and
  `Papers.arxiv_2504_03002.monotonic_mapping_repaired`:
  exact necessary-and-sufficient characterization and sharp repaired version of Lemma 3.10.
* `Papers.arxiv_2504_03002.selectiveCost_eq`,
  `Papers.arxiv_2504_03002.selectiveCost_savings`, and
  `Papers.arxiv_2504_03002.selectiveCost_lt_fullEncryptionCost`:
  communication cost formula, exact savings, and strict reduction under selective parameter
  encryption (Lemma 3.13, `main.tex:233-242`).
-/

public section

namespace Papers.arxiv_2504_03002

/-! ### Lemma 3.10: Monotonic Mapping Property -/

section MonotonicMapping

/-- Counterexample to the literal statement of Lemma 3.10 (`\label{monotonic_lemma}`,
`main.tex:202-210`): even when `S(w)_j = f(ρ(w)_j)` for a strictly monotone transformation
`f : ℝ → ℝ` with `f 0 = 0` and nonnegative risk `ρ(w)_j ≥ 0`, the bound `S(w)_j ≤ c * ρ(w)_j`
need not hold for all `c ≥ 1` (take `f(x) = 2x`, `ρ(w)_0 = 1`, `c = 1`). -/
theorem monotonic_mapping_counterexample :
    ∃ (S ρ : SensitivityMap 1) (f : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      StrictMono f ∧ f 0 = 0 ∧
      (∀ v j, S v j = f (ρ v j)) ∧
      (∀ j, 0 ≤ ρ w j) ∧
      1 ≤ c ∧
      ¬ (S w 0 ≤ c * ρ w 0) := by
  let f : ℝ → ℝ := fun x => 2 * x
  let ρ : SensitivityMap 1 := fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ))
  let S : SensitivityMap 1 := fun v => WithLp.toLp 2 (fun j => f (ρ v j))
  refine ⟨S, ρ, f, 0, 1, ?_, ?_, ?_, ?_, le_rfl, ?_⟩
  · intro x y hxy
    dsimp only [f]
    linarith
  · simp [f]
  · intro v j
    rfl
  · intro j
    simp [ρ]
  · simp [S, ρ, f]

/-- Counterexample showing nonnegativity of the risk measure `ρ(w)_j ≥ 0` is also essential in
Lemma 3.10 (`\label{monotonic_lemma}`, `main.tex:202-210`): even for `f = id`, if `ρ(w)_0 = -1`
and `c = 2 ≥ 1`, then `S(w)_0 = -1 > -2 = c * ρ(w)_0`. -/
theorem monotonic_mapping_negative_risk_counterexample :
    ∃ (S ρ : SensitivityMap 1) (w : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      (∀ v j, S v j = ρ v j) ∧ 1 ≤ c ∧ ¬ (S w 0 ≤ c * ρ w 0) := by
  let ρ : SensitivityMap 1 := fun _ => WithLp.toLp 2 (fun _ => (-1 : ℝ))
  refine ⟨ρ, ρ, 0, 2, fun _ _ => rfl, by norm_num, ?_⟩
  simp [ρ]

/-- Exact characterization of the inequality `∀ c ≥ 1, s ≤ c * r`: it holds if and only if
`0 ≤ r` and `s ≤ r`. -/
theorem le_mul_for_all_ge_one_iff {s r : ℝ} :
    (∀ c : ℝ, 1 ≤ c → s ≤ c * r) ↔ 0 ≤ r ∧ s ≤ r := by
  constructor
  · intro h
    have hsr : s ≤ r := by simpa only [one_mul] using h 1 le_rfl
    refine ⟨?_, hsr⟩
    by_contra hr
    push Not at hr
    have hneg : 0 < -r := neg_pos.mpr hr
    let c : ℝ := max 1 ((|s| + 1) / (-r))
    have hc1 : 1 ≤ c := le_max_left _ _
    have hle : s ≤ c * r := h c hc1
    have hc2 : (|s| + 1) / (-r) ≤ c := le_max_right _ _
    have hmul : c * (-r) ≥ |s| + 1 := by
      have := mul_le_mul_of_nonneg_right hc2 hneg.le
      rwa [div_mul_cancel₀ _ hneg.ne'] at this
    have hsle : -|s| ≤ s := neg_abs_le s
    linarith
  · rintro ⟨hr, hsr⟩ c hc
    have hmul : 1 * r ≤ c * r := mul_le_mul_of_nonneg_right hc hr
    linarith

/-- Sharp repaired Lemma 3.10 (`\label{monotonic_lemma}`, `main.tex:202-210`): if the sensitivity
map `S(w)_j = f(ρ(w)_j)` is a transformation of a nonnegative risk measure `ρ(w)_j ≥ 0` with
linear growth bound `f x ≤ c₀ * x` on `[0, ∞)`, then `S(w)_j ≤ c * ρ(w)_j` holds for all `c ≥ c₀`
and all coordinates `j`. -/
theorem monotonic_mapping_repaired {d : ℕ} (S ρ : SensitivityMap d) (f : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {c₀ c : ℝ}
    (hmap : ∀ j, S w j = f (ρ w j))
    (hrho : ∀ j, 0 ≤ ρ w j)
    (hbound : ∀ x, 0 ≤ x → f x ≤ c₀ * x)
    (hc : c₀ ≤ c) :
    ∀ j : Fin d, S w j ≤ c * ρ w j := by
  intro j
  rw [hmap j]
  calc f (ρ w j) ≤ c₀ * ρ w j := hbound (ρ w j) (hrho j)
    _ ≤ c * ρ w j := mul_le_mul_of_nonneg_right hc (hrho j)

/-- Specialization of `monotonic_mapping_repaired` for `c₀ = 1` (sub-identity sensitivity
transformation `f x ≤ x` on `[0, ∞)`): `S(w)_j ≤ c * ρ(w)_j` for every `c ≥ 1`. -/
theorem monotonic_mapping_subidentity {d : ℕ} (S ρ : SensitivityMap d) (f : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d))
    (hmap : ∀ j, S w j = f (ρ w j))
    (hrho : ∀ j, 0 ≤ ρ w j)
    (hsub : ∀ x, 0 ≤ x → f x ≤ x)
    {c : ℝ} (hc : 1 ≤ c) :
    ∀ j : Fin d, S w j ≤ c * ρ w j :=
  monotonic_mapping_repaired S ρ f w hmap hrho (fun x hx => by simpa only [one_mul] using hsub x hx)
    hc

/-- Non-degenerate intended-domain witness (`d = 3`, strictly monotone sub-identity transformation
`f(x) = x / (1 + x)` on nonnegative `ℓ₁`-magnitude risk `ρ(w)_j = |w_j|`) satisfying the
hypotheses of `monotonic_mapping_subidentity`. -/
theorem monotonic_mapping_nonvacuity :
    ∃ (S ρ : SensitivityMap 3) (f : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 3)),
      StrictMonoOn f (Set.Ici 0) ∧
      (∀ j, S w j = f (ρ w j)) ∧
      (∀ j, 0 ≤ ρ w j) ∧
      (∀ x, 0 ≤ x → f x ≤ x) ∧
      (∀ c : ℝ, 1 ≤ c → ∀ j : Fin 3, S w j ≤ c * ρ w j) := by
  let f : ℝ → ℝ := fun x => x / (1 + x)
  let ρ : SensitivityMap 3 := fun v => WithLp.toLp 2 (fun j => |v j|)
  let S : SensitivityMap 3 := fun v => WithLp.toLp 2 (fun j => f (ρ v j))
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
  have hsub : ∀ x : ℝ, 0 ≤ x → f x ≤ x := by
    intro x hx
    dsimp only [f]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + x)]
    nlinarith
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    have hy0 : (0 : ℝ) ≤ y := hy
    dsimp only [f]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨S, ρ, f, w, hmono, fun _ => rfl, fun j => abs_nonneg _, hsub, ?_⟩
  intro c hc
  exact monotonic_mapping_subidentity S ρ f w (fun _ => rfl) (fun j => abs_nonneg _) hsub hc

end MonotonicMapping

/-! ### Lemma 3.13: Communication Reduction -/

section CommunicationReduction

/-- Exact communication cost under selective parameter encryption
(Lemma 3.13, `main.tex:233-239`):
`selectiveCost S w τ cEnc cPlain = |I_enc| * C_enc + |I_plain| * C_plain`. -/
theorem selectiveCost_eq {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ cEnc cPlain : ℝ) :
    selectiveCost S w τ cEnc cPlain =
      ((encIndices S w τ).card : ℝ) * cEnc + ((plainIndices S w τ).card : ℝ) * cPlain := by
  rw [selectiveCost_eq_sum, ← encIndices_union_plainIndices S w τ,
    Finset.sum_union (disjoint_encIndices_plainIndices S w τ)]
  have h1 :
      ∑ j ∈ encIndices S w τ, selectiveCoordCost S w τ cEnc cPlain j =
        ((encIndices S w τ).card : ℝ) * cEnc := by
    calc ∑ j ∈ encIndices S w τ, selectiveCoordCost S w τ cEnc cPlain j
        = ∑ _j ∈ encIndices S w τ, cEnc :=
          Finset.sum_congr rfl fun j hj => selectiveCoordCost_of_mem hj
      _ = ((encIndices S w τ).card : ℝ) * cEnc := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h2 :
      ∑ j ∈ plainIndices S w τ, selectiveCoordCost S w τ cEnc cPlain j =
        ((plainIndices S w τ).card : ℝ) * cPlain := by
    have hdisj := Finset.disjoint_right.mp (disjoint_encIndices_plainIndices S w τ)
    calc ∑ j ∈ plainIndices S w τ, selectiveCoordCost S w τ cEnc cPlain j
        = ∑ _j ∈ plainIndices S w τ, cPlain :=
          Finset.sum_congr rfl fun j hj => selectiveCoordCost_of_not_mem (hdisj hj)
      _ = ((plainIndices S w τ).card : ℝ) * cPlain := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]

/-- Exact communication cost savings of selective parameter encryption over full encryption:
`d * C_enc - (|I_enc| * C_enc + |I_plain| * C_plain) = |I_plain| * (C_enc - C_plain)`. -/
theorem selectiveCost_savings {d : ℕ} (S : SensitivityMap d) (w : EuclideanSpace ℝ (Fin d))
    (τ cEnc cPlain : ℝ) :
    fullEncryptionCost d cEnc - selectiveCost S w τ cEnc cPlain =
      ((plainIndices S w τ).card : ℝ) * (cEnc - cPlain) := by
  rw [selectiveCost_eq, fullEncryptionCost_eq]
  have hcard : ((encIndices S w τ).card : ℝ) + ((plainIndices S w τ).card : ℝ) = (d : ℝ) := by
    exact_mod_cast card_encIndices_add_card_plainIndices S w τ
  rw [← hcard]
  ring

/-- Non-strict communication cost bound: whenever plaintext transmission is no costlier than
encrypted transmission (`cPlain ≤ cEnc`), selective encryption costs at most full encryption. -/
theorem selectiveCost_le_fullEncryptionCost {d : ℕ} (S : SensitivityMap d)
    (w : EuclideanSpace ℝ (Fin d)) (τ cEnc cPlain : ℝ) (hcost : cPlain ≤ cEnc) :
    selectiveCost S w τ cEnc cPlain ≤ fullEncryptionCost d cEnc := by
  have hsav := selectiveCost_savings S w τ cEnc cPlain
  have hnonneg : 0 ≤ ((plainIndices S w τ).card : ℝ) * (cEnc - cPlain) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hcost)
  linarith

/-- **Communication Reduction** (Lemma 3.13, `main.tex:233-242`):
if `C_plain < C_enc` and fewer than `d` parameters are encrypted (`|I_enc| < d`), then selective
parameter encryption strictly reduces communication cost compared to encrypting all `d` parameters.
-/
theorem selectiveCost_lt_fullEncryptionCost {d : ℕ} (S : SensitivityMap d)
    (w : EuclideanSpace ℝ (Fin d)) (τ cEnc cPlain : ℝ)
    (hcost : cPlain < cEnc) (hstrict : (encIndices S w τ).card < d) :
    selectiveCost S w τ cEnc cPlain < fullEncryptionCost d cEnc := by
  have hcard := card_encIndices_add_card_plainIndices S w τ
  have hplainPos : (0 : ℝ) < ((plainIndices S w τ).card : ℝ) := by
    exact_mod_cast (show 0 < (plainIndices S w τ).card by omega)
  have hsav := selectiveCost_savings S w τ cEnc cPlain
  have hpos : 0 < ((plainIndices S w τ).card : ℝ) * (cEnc - cPlain) :=
    mul_pos hplainPos (sub_pos.mpr hcost)
  linarith

/-- Concrete non-degenerate witness for Lemma 3.13 matching Section 7 (`main.tex:717`):
magnitude sensitivity `S(w)_j = |w_j|` on `d = 4` with threshold `τ = 5`, `C_enc = 10`,
`C_plain = 1`, where 2 coordinates exceed `5` and 2 stay in plaintext (`22 < 40`). -/
theorem selectiveCost_nonvacuity :
    ∃ (S : SensitivityMap 4) (w : EuclideanSpace ℝ (Fin 4)) (τ cEnc cPlain : ℝ),
      0 < τ ∧ 0 < cEnc ∧ cPlain < cEnc ∧
      (encIndices S w τ).card < 4 ∧
      selectiveCost S w τ cEnc cPlain = 22 ∧
      selectiveCost S w τ cEnc cPlain < fullEncryptionCost 4 cEnc := by
  let S : SensitivityMap 4 := fun v => WithLp.toLp 2 (fun j => |v j|)
  let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 7, 3, 9]
  have henc : encIndices S w 5 = {1, 3} := by
    ext j
    rw [mem_encIndices_iff]
    fin_cases j <;> simp [S, w] <;> norm_num
  have hcardEnc : (encIndices S w 5).card = 2 := by
    rw [henc]
    decide
  have hcardPlain : (plainIndices S w 5).card = 2 := by
    have hsum := card_encIndices_add_card_plainIndices S w 5
    omega
  refine ⟨S, w, 5, 10, 1, by norm_num, by norm_num, by norm_num, by omega, ?_, ?_⟩
  · rw [selectiveCost_eq, hcardEnc, hcardPlain]
    norm_num
  · exact selectiveCost_lt_fullEncryptionCost S w 5 10 1 (by norm_num) (by omega)

end CommunicationReduction

end Papers.arxiv_2504_03002
