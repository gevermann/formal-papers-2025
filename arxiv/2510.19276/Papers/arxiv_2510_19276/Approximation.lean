module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19276.SRE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Universal `ℓ₁` and `ℓ_∞` Approximation and Non-Degenerate Witnesses

Formalization of Section 6 (*Approximation and Statistical Inference for Stochastic Languages*,
`main.tex:737-858`) of *Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`), together
with unconditional non-degenerate witnesses for the main structures and predicates.

## Main definitions

* `Papers.arxiv_2510_19276.l1Dist`, `linftyDist`: `ℓ₁` (total-variation) and `ℓ_∞` (supremum)
  distances between quantitative languages (`main.tex:748-776`).
* `wordDiracWFA`: `(w.length + 1)`-state nonnegative WFA realizing `dirac w`.

## Main results

* `dirac_isRationalNonneg`, `isRationalNonneg_finset_sum`, `isRationalNonneg_of_finite_support`:
  every finite-support nonnegative quantitative language is rational over `ℝ≥0`.
* `universal_l1_approx` (`thm:universal-sup-approx`, `main.tex:752-776`): `S^{rat}_{ℝ≥0}(α*)` is
  dense in `Stoch(α*)` under both the `ℓ₁` and `ℓ_∞` metrics, with exact truncation bound
  `‖f - r_S‖₁ = 2(1 - f(S)) < ε`.
* `universal_l1_approx_sre`: SREs are dense in `{f ∈ Stoch(α*) | f [] = 0}` under `ℓ₁` and `ℓ_∞`.
* `exists_nontrivial_stochastic_sre_witness`, `exists_nontrivial_stochastic_rational_nil_pos`:
  non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2510_19276

open Filter Finset Matrix Topology
open scoped BigOperators

/-! ### `ℓ₁` and `ℓ_∞` distances and finite-support rationality -/

section FiniteSupportRational

variable {α : Type*}

/-- The `ℓ₁` distance `‖f - g‖₁ = ∑_{w ∈ α*} |f(w) - g(w)|` between quantitative languages
(`main.tex:748-755`). -/
noncomputable def l1Dist (f g : QuantLang α) : ℝ :=
  ∑' w : List α, |f w - g w|

/-- The `ℓ_∞` (supremum) distance `‖f - g‖_∞ = sup_{w ∈ α*} |f(w) - g(w)|` (`main.tex:774-775`).
-/
noncomputable def linftyDist (f g : QuantLang α) : ℝ :=
  ⨆ w : List α, |f w - g w|

/-- Nonnegative `(w.length + 1)`-state chain WFA realizing the word Dirac distribution `dirac w`.
-/
def wordDiracWFA [DecidableEq α] (w : List α) : WFA α (Fin (w.length + 1)) where
  lam i := if i.1 = 0 then 1 else 0
  mu a := Matrix.of fun i j : Fin (w.length + 1) ↦
    if h : i.1 < w.length then
      if j.1 = i.1 + 1 ∧ w[i.1] = a then 1 else 0
    else 0
  gam i := if i.1 = w.length then 1 else 0

theorem wordDiracWFA_isNonneg [DecidableEq α] (w : List α) : (wordDiracWFA w).IsNonneg := by
  rw [WFA.isNonneg_iff]
  refine ⟨fun i ↦ by dsimp [wordDiracWFA]; split_ifs <;> norm_num,
    fun a i j ↦ by dsimp [wordDiracWFA]; split_ifs <;> norm_num,
    fun i ↦ by dsimp [wordDiracWFA]; split_ifs <;> norm_num⟩

private theorem wordDiracWFA_tail [DecidableEq α] (w u : List α) (i : Fin (w.length + 1)) :
    (wordDiracWFA w).tail u i = if u = w.drop i.1 then 1 else 0 := by
  induction u generalizing i with
  | nil =>
    rw [Cslib.Automata.Weighted.Rep.tail]
    dsimp [wordDiracWFA]
    by_cases hi : i.1 = w.length
    · simp [hi]
    · have hlt : i.1 < w.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
      have hne : w.drop i.1 ≠ [] := by
        intro h
        have := List.drop_eq_nil_iff.mp h
        omega
      simp [hi, Ne.symm hne]
  | cons a u ih =>
    rw [Cslib.Automata.Weighted.Rep.tail]
    simp only [mulVec, dotProduct]
    by_cases hi : i.1 < w.length
    · let i' : Fin (w.length + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hi⟩
      rw [Finset.sum_eq_single i']
      · rw [ih i']
        have hdrop : w.drop i.1 = w[i.1] :: w.drop (i.1 + 1) := List.drop_eq_getElem_cons hi
        dsimp [wordDiracWFA, i']
        simp only [hi, ↓reduceDIte]
        by_cases ha : w[i.1] = a
        · subst ha
          rw [hdrop]
          simp only [↓reduceIte, one_mul, List.cons.injEq, true_and]
        · rw [hdrop]
          simp only [ha, and_false, ↓reduceIte, zero_mul, List.cons.injEq, Ne.symm ha, false_and]
      · intro j _ hji'
        have hne : j.1 ≠ i.1 + 1 := fun h ↦ hji' (Fin.ext h)
        dsimp [wordDiracWFA]
        simp [hi, hne]
      · intro habs; exact (habs (Finset.mem_univ i')).elim
    · have hdrop : w.drop i.1 = [] := List.drop_eq_nil_iff.mpr (not_lt.mp hi)
      rw [hdrop]
      simp only [List.cons_ne_nil, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp [wordDiracWFA]
      simp [hi]

/-- `wordDiracWFA w` realizes the word Dirac distribution `dirac w`. -/
theorem wordDiracWFA_series [DecidableEq α] (w : List α) :
    (wordDiracWFA w).series = dirac w := by
  funext u
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
  · rw [wordDiracWFA_tail]
    dsimp [wordDiracWFA]
    simp only [one_mul, List.drop_zero]
    by_cases h : u = w
    · subst h; simp [dirac_self]
    · simp [h, dirac_of_ne h]
  · intro i _ hi0
    simp [wordDiracWFA, hi0]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Every word Dirac distribution `dirac w` is rational over `ℝ≥0`. -/
theorem dirac_isRationalNonneg (w : List α) : IsRationalNonneg (dirac w) := by
  classical
  rw [← wordDiracWFA_series w]
  exact isRationalNonneg_of_wfa (wordDiracWFA w) (wordDiracWFA_isNonneg w)

/-- The zero language is rational over `ℝ≥0`. -/
theorem isRationalNonneg_zero : IsRationalNonneg (0 : QuantLang α) := by
  rw [isRationalNonneg_iff]
  refine ⟨0, { lam := Fin.elim0, mu := fun _ ↦ Matrix.of fun i _ ↦ Fin.elim0 i, gam := Fin.elim0 },
    ?_, ?_⟩
  · rw [WFA.isNonneg_iff]
    exact ⟨fun i ↦ Fin.elim0 i, fun _ i _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · funext w
    simp [Cslib.Automata.Weighted.Rep.series, dotProduct]

/-- Rational nonnegative languages are closed under nonnegative scalar multiplication. -/
theorem isRationalNonneg_smul {c : ℝ} (hc : 0 ≤ c) {f : QuantLang α} (hf : IsRationalNonneg f) :
    IsRationalNonneg (fun w ↦ c * f w) := by
  rw [isRationalNonneg_iff] at hf ⊢
  rcases hf with ⟨n, W, hW, rfl⟩
  have hW' := WFA.isNonneg_iff.mp hW
  let Wc : WFA α (Fin n) := { lam := fun q ↦ c * W.lam q, mu := W.mu, gam := W.gam }
  refine ⟨n, Wc, WFA.isNonneg_iff.mpr ⟨fun q ↦ mul_nonneg hc (hW'.1 q), hW'.2.1, hW'.2.2⟩, ?_⟩
  have htail : ∀ w : List α, Wc.tail w = W.tail w := fun w ↦ by
    induction w with
    | nil => rfl
    | cons a w ih => simp [Cslib.Automata.Weighted.Rep.tail, Wc, ih]
  funext w
  simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Wc, htail w, mul_assoc,
    ← Finset.mul_sum]

/-- Rational nonnegative languages are closed under addition (disjoint union of WFAs). -/
theorem isRationalNonneg_add {f₁ f₂ : QuantLang α}
    (h₁ : IsRationalNonneg f₁) (h₂ : IsRationalNonneg f₂) :
    IsRationalNonneg (fun w ↦ f₁ w + f₂ w) := by
  rw [isRationalNonneg_iff] at h₁ h₂
  rcases h₁ with ⟨n₁, W₁, hW₁, rfl⟩
  rcases h₂ with ⟨n₂, W₂, hW₂, rfl⟩
  have hW₁' := WFA.isNonneg_iff.mp hW₁
  have hW₂' := WFA.isNonneg_iff.mp hW₂
  let W : WFA α (Fin n₁ ⊕ Fin n₂) :=
    { lam := Sum.elim W₁.lam W₂.lam
      mu := fun a ↦ Matrix.fromBlocks (W₁.mu a) 0 0 (W₂.mu a)
      gam := Sum.elim W₁.gam W₂.gam }
  have hWnn : W.IsNonneg := by
    rw [WFA.isNonneg_iff]
    refine ⟨fun q ↦ by cases q; exacts [hW₁'.1 _, hW₂'.1 _],
      fun a i j ↦ by cases i <;> cases j <;> simp [W, hW₁'.2.1, hW₂'.2.1],
      fun q ↦ by cases q; exacts [hW₁'.2.2 _, hW₂'.2.2 _]⟩
  have htail : ∀ w : List α,
      (∀ q₁, W.tail w (Sum.inl q₁) = W₁.tail w q₁) ∧
      (∀ q₂, W.tail w (Sum.inr q₂) = W₂.tail w q₂) := fun w ↦ by
    induction w with
    | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | cons a w ih =>
      refine ⟨fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
      · rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, ih.1, ih.2]
        simp [W]
      · rw [Cslib.Automata.Weighted.Rep.tail, Cslib.Automata.Weighted.Rep.tail]
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, ih.1, ih.2]
        simp [W]
  have hser : W.series = fun w ↦ W₁.series w + W₂.series w := by
    funext w
    simp only [Cslib.Automata.Weighted.Rep.series, dotProduct, Fintype.sum_sum_type,
      (htail w).1, (htail w).2]
    simp [W]
  rw [← hser]
  exact isRationalNonneg_of_wfa W hWnn

/-- Rational nonnegative languages are closed under finite sums. -/
theorem isRationalNonneg_finset_sum {ι : Type*} (s : Finset ι) (f : ι → QuantLang α)
    (hf : ∀ i ∈ s, IsRationalNonneg (f i)) :
    IsRationalNonneg (fun w ↦ ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun w : List α ↦ ∑ i ∈ (∅ : Finset ι), f i w) = (0 : QuantLang α) := by
      funext w; simp
    rw [h0]
    exact isRationalNonneg_zero
  | @insert a s ha ih =>
    have hsum : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      funext w; exact Finset.sum_insert ha
    rw [hsum]
    exact isRationalNonneg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any nonnegative quantitative language vanishing outside a finite set `S` is rational over `ℝ≥0`
(`main.tex:769-770`). -/
theorem isRationalNonneg_of_finite_support {f : QuantLang α} (hnn : ∀ w, 0 ≤ f w)
    (S : Finset (List α)) (hsupp : ∀ w ∉ S, f w = 0) : IsRationalNonneg f := by
  have heq : f = fun w ↦ ∑ u ∈ S, f u * dirac u w := by
    funext w
    by_cases hw : w ∈ S
    · rw [Finset.sum_eq_single w]
      · rw [dirac_self, mul_one]
      · intro u _ huw
        rw [dirac_of_ne (Ne.symm huw), mul_zero]
      · intro habs; exact (habs hw).elim
    · rw [hsupp w hw]
      symm
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : w ≠ u := fun h ↦ hw (h ▸ hu)
      rw [dirac_of_ne hne, mul_zero]
  rw [heq]
  exact isRationalNonneg_finset_sum S (fun u w ↦ f u * dirac u w)
    fun u _ ↦ isRationalNonneg_smul (hnn u) (dirac_isRationalNonneg u)

end FiniteSupportRational

/-! ### Theorem `thm:universal-sup-approx`: Universal approximation (`main.tex:752-776`) -/

section UniversalApproximation

variable {α : Type*}

/-- **Theorem `thm:universal-sup-approx`** (Universal Approximation, `main.tex:752-776`):
for every stochastic language `f ∈ Stoch(α*)` and every `ε > 0`, there exists a stochastic rational
language `r ∈ S^{rat}_{ℝ≥0}(α*)` with finite support satisfying `‖f - r‖₁ < ε` (and hence also
`‖f - r‖_∞ < ε` and `∀ w, |f w - r w| < ε`). -/
theorem universal_l1_approx {f : QuantLang α} (hf : IsStochastic f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : QuantLang α, IsStochasticRational r ∧ Summable (fun w ↦ |f w - r w|) ∧
      l1Dist f r < ε ∧ linftyDist f r < ε ∧ ∀ w : List α, |f w - r w| < ε := by
  classical
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : 2 * δ ≤ ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlim : Tendsto (fun S : Finset (List α) ↦ ∑ w ∈ S, f w) atTop (𝓝 1) := hf.hasSum
  obtain ⟨S, hS_gt⟩ := (hlim.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).exists
  let M : ℝ := ∑ w ∈ S, f w
  have hM_gt : 1 - δ < M := hS_gt
  have hM_pos : 0 < M := by linarith
  have hM_le : M ≤ 1 := sum_le_hasSum S (fun w _ ↦ hf.nonneg w) hf.hasSum
  let r : QuantLang α := fun w ↦ if w ∈ S then f w / M else 0
  have hr_nn : ∀ w, 0 ≤ r w := fun w ↦ by
    dsimp only [r]
    split_ifs
    · exact div_nonneg (hf.nonneg w) hM_pos.le
    · exact le_rfl
  have hr_sum : HasSum r 1 := by
    have hfin : HasSum r (∑ w ∈ S, r w) :=
      hasSum_sum_of_ne_finset_zero (f := r) (s := S) (fun w hw ↦ by simp [r, hw])
    have hval : ∑ w ∈ S, r w = 1 := by
      have heq : ∑ w ∈ S, r w = (∑ w ∈ S, f w) / M := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w hw ↦ by simp [r, hw]
      rw [heq]
      exact div_self hM_pos.ne'
    rwa [hval] at hfin
  have hr_rat : IsRationalNonneg r :=
    isRationalNonneg_of_finite_support hr_nn S fun w hw ↦ by simp [r, hw]
  have hr_stoch_rat : IsStochasticRational r :=
    isStochasticRational_iff.mpr ⟨isStochastic_mk hr_nn hr_sum, hr_rat⟩
  have hdiff_in : ∀ w ∈ S, |f w - r w| = f w / M - f w := fun w hw ↦ by
    have hrw : r w = f w / M := by simp [r, hw]
    rw [hrw, abs_sub_comm]
    have hge : f w ≤ f w / M := le_div_iff₀ hM_pos |>.mpr
      (mul_le_of_le_one_right (hf.nonneg w) hM_le)
    exact abs_of_nonneg (sub_nonneg.mpr hge)
  have hdiff_out : ∀ w ∉ S, |f w - r w| = f w := fun w hw ↦ by
    simp [r, hw, abs_of_nonneg (hf.nonneg w)]
  have hdiff_split : (fun w ↦ |f w - r w|) =
      fun w ↦ f w + (if w ∈ S then f w / M - 2 * f w else 0) := by
    funext w
    by_cases hw : w ∈ S
    · rw [hdiff_in w hw]; simp [hw]; ring
    · rw [hdiff_out w hw]; simp [hw]
  have hcorr_sum : HasSum (fun w ↦ if w ∈ S then f w / M - 2 * f w else 0) (1 - 2 * M) := by
    have hfin : HasSum (fun w ↦ if w ∈ S then f w / M - 2 * f w else 0)
        (∑ w ∈ S, (if w ∈ S then f w / M - 2 * f w else 0)) :=
      hasSum_sum_of_ne_finset_zero
        (f := fun w ↦ if w ∈ S then f w / M - 2 * f w else 0) (s := S) (fun w hw ↦ by simp [hw])
    have hval : ∑ w ∈ S, (if w ∈ S then f w / M - 2 * f w else 0) = 1 - 2 * M := by
      have heq : ∑ w ∈ S, (if w ∈ S then f w / M - 2 * f w else 0) =
          (∑ w ∈ S, f w) / M - 2 * (∑ w ∈ S, f w) := by
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w hw ↦ by simp [hw]
      rw [heq]
      change M / M - 2 * M = 1 - 2 * M
      rw [div_self hM_pos.ne']
    rwa [hval] at hfin
  have hl1_hasSum : HasSum (fun w ↦ |f w - r w|) (2 * (1 - M)) := by
    rw [hdiff_split]
    have hadd := hf.hasSum.add hcorr_sum
    have hval : 1 + (1 - 2 * M) = 2 * (1 - M) := by ring
    rwa [hval] at hadd
  have hl1_eq : l1Dist f r = 2 * (1 - M) := hl1_hasSum.tsum_eq
  have hl1_lt : l1Dist f r < ε := by rw [hl1_eq]; linarith
  have hpt_le : ∀ w : List α, |f w - r w| ≤ l1Dist f r := fun w ↦ by
    rw [hl1_eq]
    exact le_hasSum hl1_hasSum w fun u _ ↦ abs_nonneg _
  have hlinf_le : linftyDist f r ≤ l1Dist f r := by
    rw [linftyDist]
    exact ciSup_le hpt_le
  refine ⟨r, hr_stoch_rat, hl1_hasSum.summable, hl1_lt, lt_of_le_of_lt hlinf_le hl1_lt,
    fun w ↦ lt_of_le_of_lt (hpt_le w) hl1_lt⟩

/-- **SRE density on `ε`-free stochastic languages**: for every stochastic language `f` with
`f [] = 0` and every `ε > 0`, there exists an `r : SRE α` with `‖f - ⟦r⟧‖₁ < ε` and
`‖f - ⟦r⟧‖_∞ < ε`. -/
theorem universal_l1_approx_sre [Finite α] {f : QuantLang α}
    (hf : IsStochastic f) (heps : f [] = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : SRE α, Summable (fun w ↦ |f w - r.semantics w|) ∧
      l1Dist f r.semantics < ε ∧ linftyDist f r.semantics < ε ∧
      ∀ w : List α, |f w - r.semantics w| < ε := by
  classical
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : 2 * δ ≤ ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlim : Tendsto (fun S : Finset (List α) ↦ ∑ w ∈ S, f w) atTop (𝓝 1) := hf.hasSum
  obtain ⟨S, hS_gt⟩ := (hlim.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).exists
  let M : ℝ := ∑ w ∈ S, f w
  have hM_gt : 1 - δ < M := hS_gt
  have hM_pos : 0 < M := by linarith
  have hM_le : M ≤ 1 := sum_le_hasSum S (fun w _ ↦ hf.nonneg w) hf.hasSum
  let g : QuantLang α := fun w ↦ if w ∈ S then f w / M else 0
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ by
    dsimp only [g]
    split_ifs
    · exact div_nonneg (hf.nonneg w) hM_pos.le
    · exact le_rfl
  have hg_sum : HasSum g 1 := by
    have hfin : HasSum g (∑ w ∈ S, g w) :=
      hasSum_sum_of_ne_finset_zero (f := g) (s := S) (fun w hw ↦ by simp [g, hw])
    have hval : ∑ w ∈ S, g w = 1 := by
      have heq : ∑ w ∈ S, g w = (∑ w ∈ S, f w) / M := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w hw ↦ by simp [g, hw]
      rw [heq]; exact div_self hM_pos.ne'
    rwa [hval] at hfin
  have hg_rat : IsStochasticRational g :=
    isStochasticRational_iff.mpr ⟨isStochastic_mk hg_nn hg_sum,
      isRationalNonneg_of_finite_support hg_nn S fun w hw ↦ by simp [g, hw]⟩
  have hg_nil : g [] = 0 := by
    dsimp only [g]; split_ifs <;> simp [heps]
  obtain ⟨r, hr⟩ := automata_to_sre_of_nil_zero hg_rat hg_nil
  have hdiff_split : (fun w ↦ |f w - g w|) =
      fun w ↦ f w + (if w ∈ S then f w / M - 2 * f w else 0) := by
    funext w
    by_cases hw : w ∈ S
    · have hgw : g w = f w / M := by simp [g, hw]
      rw [hgw, abs_sub_comm]
      have hge : f w ≤ f w / M := le_div_iff₀ hM_pos |>.mpr
        (mul_le_of_le_one_right (hf.nonneg w) hM_le)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]; simp [hw]; ring
    · simp [g, hw, abs_of_nonneg (hf.nonneg w)]
  have hcorr_sum : HasSum (fun w ↦ if w ∈ S then f w / M - 2 * f w else 0) (1 - 2 * M) := by
    have hfin : HasSum (fun w ↦ if w ∈ S then f w / M - 2 * f w else 0)
        (∑ w ∈ S, (if w ∈ S then f w / M - 2 * f w else 0)) :=
      hasSum_sum_of_ne_finset_zero
        (f := fun w ↦ if w ∈ S then f w / M - 2 * f w else 0) (s := S) (fun w hw ↦ by simp [hw])
    have hval : ∑ w ∈ S, (if w ∈ S then f w / M - 2 * f w else 0) = 1 - 2 * M := by
      have heq : ∑ w ∈ S, (if w ∈ S then f w / M - 2 * f w else 0) =
          (∑ w ∈ S, f w) / M - 2 * (∑ w ∈ S, f w) := by
        rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w hw ↦ by simp [hw]
      rw [heq]
      change M / M - 2 * M = 1 - 2 * M
      rw [div_self hM_pos.ne']
    rwa [hval] at hfin
  have hl1_hasSum : HasSum (fun w ↦ |f w - g w|) (2 * (1 - M)) := by
    rw [hdiff_split]
    have hadd := hf.hasSum.add hcorr_sum
    have hval : 1 + (1 - 2 * M) = 2 * (1 - M) := by ring
    rwa [hval] at hadd
  have hl1_eq : l1Dist f g = 2 * (1 - M) := hl1_hasSum.tsum_eq
  have hl1_lt : l1Dist f g < ε := by rw [hl1_eq]; linarith
  have hpt_le : ∀ w : List α, |f w - g w| ≤ l1Dist f g := fun w ↦ by
    rw [hl1_eq]
    exact le_hasSum hl1_hasSum w fun u _ ↦ abs_nonneg _
  have hlinf_le : linftyDist f g ≤ l1Dist f g := by
    rw [linftyDist]; exact ciSup_le hpt_le
  rw [← hr] at hl1_hasSum hl1_lt hpt_le hlinf_le
  exact ⟨r, hl1_hasSum.summable, hl1_lt, lt_of_le_of_lt hlinf_le hl1_lt,
    fun w ↦ lt_of_le_of_lt (hpt_le w) hl1_lt⟩

end UniversalApproximation

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section NonDegenerateWitnesses

/-- Non-degenerate witness: the geometric SRE `(δ_true)^*_{1/2}` over `Bool` realizes a stochastic
rational language supported on infinitely many words, with `f [] = 0`, realized by a normalized
locally stochastic WFA of spectral radius `< 1`. -/
theorem exists_nontrivial_stochastic_sre_witness :
    ∃ (r : SRE Bool) (n : ℕ) (W : WFA Bool (Fin n)),
      W.IsNormalizedLocallyStochastic ∧ matrixSpectralRadius W.totalMatrix < 1 ∧
      W.series = r.semantics ∧ IsStochasticRational r.semantics ∧
      r.semantics [true] = 1 / 2 ∧ r.semantics [true, true] = 1 / 4 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let r : SRE Bool := SRE.star (1 / 2) hp (SRE.atom true)
  obtain ⟨n, W, hnorm, hrad, hser⟩ := sre_to_automaton r
  have hrat : IsStochasticRational r.semantics :=
    ((kleene_characterisation_nil_zero r.semantics).mp
      ((mem_sreClosure_iff_exists_sre r.semantics).mpr ⟨r, rfl⟩)).1
  have h1 : r.semantics [true] = 1 / 2 := by
    dsimp only [r]
    rw [SRE.semantics_star, SRE.semantics_atom, discountedStar_renewal _
      (dirac_of_ne (List.cons_ne_nil true []).symm)]
    simp [dirac_self, cauchyProd_apply, Finset.sum_range_succ,
      dirac_of_ne (List.cons_ne_nil true []).symm]
  have h2 : r.semantics [true, true] = 1 / 4 := by
    dsimp only [r]
    rw [SRE.semantics_star, SRE.semantics_atom, discountedStar_renewal _
      (dirac_of_ne (List.cons_ne_nil true []).symm)]
    have hne1 : ([true, true] : List Bool) ≠ [true] := by decide
    rw [dirac_of_ne hne1, mul_zero, zero_add]
    rw [cauchyProd_apply]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]
    have h0 : dirac [true] ([] : List Bool) = 0 := dirac_of_ne (by decide)
    have h1' : discountedStar (1 / 2) (dirac [true]) [true] = 1 / 2 := by
      simpa [r, SRE.semantics_star, SRE.semantics_atom] using h1
    rw [h0, hne1 |> dirac_of_ne, dirac_self, h1']
    norm_num
  exact ⟨r, n, W, hnorm, hrad, hser, hrat, h1, h2⟩

/-- Non-degenerate witness for `kleene_characterisation_with_dirac_nil`: a stochastic rational
language over `Bool` assigning positive weight `1/2` to `[]` and `1/2` to `[true]`. -/
theorem exists_nontrivial_stochastic_rational_nil_pos :
    ∃ f : QuantLang Bool, IsStochasticRational f ∧ f [] = 1 / 2 ∧ f [true] = 1 / 2 ∧
      ¬SREClosure Bool f := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let f : QuantLang Bool := convexComb (1 / 2) (dirac []) (SRE.atom true).semantics
  have hrat : IsStochasticRational f :=
    (kleene_characterisation_with_dirac_nil f).mpr (Or.inr (Or.inr ⟨1 / 2, hp, SRE.atom true, rfl⟩))
  have hf0 : f [] = 1 / 2 := by
    simp [f, convexComb_apply, dirac_self, dirac_of_ne (List.cons_ne_nil true []).symm]
  have hf1 : f [true] = 1 / 2 := by
    simp [f, convexComb_apply, dirac_of_ne (List.cons_ne_nil true []), dirac_self]
    norm_num
  have hnot : ¬SREClosure Bool f := by
    intro hmem
    have hnil := ((kleene_characterisation_nil_zero f).mp hmem).2
    linarith
  exact ⟨f, hrat, hf0, hf1, hnot⟩

/-- Non-degenerate witness for `perron_frobenius_diag_similarity` (`thm:diag-similarity`) on the
irreducible 3×3 matrix `runningExampleWFA.totalMatrix` (`main.tex:506-515`). -/
theorem exists_nontrivial_diag_similarity_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      A.IsIrreducible ∧ matrixSpectralRadius A < 1 ∧ (∀ i, 0 < d i) ∧
      IsStrictlyRowSubStochastic (diagonal d * A * diagonal (fun i ↦ (d i)⁻¹)) := by
  have hMnn := runningExampleWFA.totalMatrix_nonneg runningExampleWFA_isNonneg
  have hirr : runningExampleWFA.totalMatrix.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hMnn]
    intro i j
    refine ⟨3, by norm_num, ?_⟩
    rw [pow_succ, pow_succ, pow_one]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, runningExampleWFA_totalMatrix] <;> norm_num
  have hrad : matrixSpectralRadius runningExampleWFA.totalMatrix < 1 := by
    rw [runningExampleWFA_spectralRadius]; norm_num
  obtain ⟨d, hd, hstrict, _⟩ := perron_frobenius_diag_similarity hirr hrad
  exact ⟨runningExampleWFA.totalMatrix, d, hirr, hrad, hd, hstrict⟩

end NonDegenerateWitnesses

end Papers.arxiv_2510_19276
