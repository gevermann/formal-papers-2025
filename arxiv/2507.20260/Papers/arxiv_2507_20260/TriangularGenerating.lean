module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, "Rook decomposition of the
   Partition function", arXiv:2507.20260 (v1), https://arxiv.org/abs/2507.20260v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20260.Defs
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Generating Functions for $F(n)$ and $R_2(n)$

This module formalizes the generating-function identities from Section 2 and Section 3 of N. Guru
Sharan, "Rook decomposition of the Partition function" (`arXiv:2507.20260v1`) under standard Lean
axioms:

- **Extremal max-rook function $F(n)$ (`maxRookMax`)**: exact triangular-interval formula
  `maxRookMax_eq_of_triNum_le_lt`, monotonicity `maxRookMax_mono`, first-difference indicator
  `maxRookMax_sub_pred_eq` (`\eqref{FExp}`), formal power series `maxRookMaxSeries` and its
  difference relation `one_sub_X_mul_maxRookMaxSeries`, and the analytic generating function
  `tsum_maxRookMax_eq` (Theorem `\ref{FGF}`) via Gauss's triangular-number theta identity
  `QSeries.tsum_pow_tri_eq_qPochhammerInf`.
- **Two-rook partition counts $R_2(n)$ (`rookPartCount 2 n`) and $\mathscr{F}_2(q)$**: low values
  (`rookPartCount_two_lt_three`, `rookPartCount_two_three`, `rookPartCount_two_four`), closed-form
  formula `rookPartCount_two_eq` (`\eqref{R2E}`) via a three-family partition classification, linear
  recurrence `rookPartCount_two_rec` (`\eqref{R2Rec}`), formal rational identity
  `rookPartSeries_two_mul_denom`, and analytic generating function `tsum_rookPartCount_two_eq`
  (`\eqref{ScrF2GF}`).

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 2 (`Introduction`, L206–226): `rookPartCount_two_lt_three`, `rookPartCount_two_three`,
  `rookPartCount_two_four`, `rookPartCount_two_eq` (`\eqref{R2E}`), `rookPartCount_two_rec`
  (`\eqref{R2Rec}`), `rookPartSeries_two_mul_denom`, and `tsum_rookPartCount_two_eq`
  (`\eqref{ScrF2GF}`).
- Section 3 (`Generating functions`, L266–312): `maxRookMax_eq_of_triNum_le_lt`,
  `maxRookMax_one`, `maxRookMax_mono`, `maxRookMax_sub_pred_eq` (`\eqref{FExp}`),
  `maxRookMaxSeries`, `one_sub_X_mul_maxRookMaxSeries`, `summable_maxRookMax_mul_pow`, and
  `tsum_maxRookMax_eq` (Theorem `\ref{FGF}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset PowerSeries

/-! ### Partition-from-list helper -/

private noncomputable def partOfList {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) : Nat.Partition n :=
  (YoungDiagram.ofRowLens w hw).toPartition
    (by rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos, hsum])

private lemma rowLens_ofPartition_partOfList {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) :
    (YoungDiagram.ofPartition (partOfList w hw hpos hsum)).rowLens = w := by
  dsimp only [partOfList]
  rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private lemma rowLen_ofPartition_partOfList {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) (i : ℕ) :
    (YoungDiagram.ofPartition (partOfList w hw hpos hsum)).rowLen i = w.getD i 0 := by
  dsimp only [partOfList]; rw [YoungDiagram.ofPartition_toPartition]
  by_cases hi : i < w.length
  · rw [YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩, Fin.getElem_fin, List.getD_eq_getElem _ _ hi]
  · have hcol : (YoungDiagram.ofRowLens w hw).colLen 0 ≤ i := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos]; omega
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hcol, List.getD_eq_default _ _ (by omega)]

private lemma eq_partOfList_iff_rowLens_eq {n : ℕ} (p : Nat.Partition n) (w : List ℕ)
    (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) :
    p = partOfList w hw hpos hsum ↔ (YoungDiagram.ofPartition p).rowLens = w := by
  constructor
  · rintro rfl; exact rowLens_ofPartition_partOfList w hw hpos hsum
  · intro h; apply YoungDiagram.ofPartition_injective; dsimp only [partOfList]
    rw [YoungDiagram.ofPartition_toPartition]
    have hcongr : ∀ {a b : List ℕ} (ha : a.SortedGE) (hb : b.SortedGE), a = b →
        YoungDiagram.ofRowLens a ha = YoungDiagram.ofRowLens b hb := by
      rintro a _ ha hb rfl; rfl
    exact YoungDiagram.ofRowLens_to_rowLens_eq_self.symm.trans (hcongr _ _ h)

/-! ### Extremal max-rook sequence `F(n)` and Theorem `\ref{FGF}` -/

private def descendingTail (k : ℕ) : List ℕ :=
  (List.range k).map fun i ↦ k - i

private lemma descendingTail_succ (k : ℕ) :
    descendingTail (k + 1) = (k + 1) :: descendingTail k := by
  simp only [descendingTail, List.range_succ_eq_map, List.map_cons, Nat.sub_zero,
    List.map_map, Function.comp_def, Nat.succ_sub_succ_eq_sub]

private lemma mem_descendingTail_pos_le {k x : ℕ} (hx : x ∈ descendingTail k) :
    0 < x ∧ x ≤ k := by
  simp only [descendingTail, List.mem_map, List.mem_range] at hx; obtain ⟨i, hi, rfl⟩ := hx; omega

private lemma sortedGE_descendingTail (k : ℕ) : (descendingTail k).SortedGE := by
  induction k with
  | zero => simp [descendingTail, List.sortedGE_nil]
  | succ k ih =>
    rw [descendingTail_succ, List.sortedGE_cons]
    exact ⟨fun b hb ↦ (mem_descendingTail_pos_le hb).2.trans (Nat.le_succ k), ih⟩

private lemma sum_descendingTail (k : ℕ) : (descendingTail k).sum = triNum k := by
  induction k with
  | zero => simp [descendingTail]
  | succ k ih => rw [descendingTail_succ, List.sum_cons, ih, triNum_succ]; omega

/-- **Exact value of `F(n)` on triangular intervals**: for `1 ≤ m` and
`triNum m ≤ n < triNum (m + 1)`, `maxRookMax n = m`. -/
theorem maxRookMax_eq_of_triNum_le_lt {m n : ℕ} (hm : 1 ≤ m)
    (hlo : triNum m ≤ n) (hhi : n < triNum (m + 1)) : maxRookMax n = m := by
  have hn : 1 ≤ n := (triNum_one.symm.trans_le (triNum_mono hm)).trans hlo
  rw [maxRookMax_eq_sup hn]
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ ?_; rw [maxRook_eq_partDurfeeTriangle]; by_contra! hgt
    have htri := triNum_mono (Nat.succ_le_of_lt hgt); rw [Nat.succ_eq_add_one] at htri
    have hle := triNum_partDurfeeTriangle_le p; omega
  · rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
    have htri_succ : triNum (k + 1) = triNum k + (k + 1) := triNum_succ k
    let w : List ℕ := (n - triNum k) :: descendingTail k
    have hw : w.SortedGE := List.sortedGE_cons.mpr
      ⟨fun b hb ↦ (mem_descendingTail_pos_le hb).2.trans (by omega), sortedGE_descendingTail k⟩
    have hpos : ∀ x ∈ w, 0 < x := fun x hx ↦ by
      rw [List.mem_cons] at hx; rcases hx with rfl | hx
      · omega
      · exact (mem_descendingTail_pos_le hx).1
    have hsum : w.sum = n := by dsimp only [w]; rw [List.sum_cons, sum_descendingTail]; omega
    let p := partOfList w hw hpos hsum
    have hdur : k + 1 ≤ partDurfeeTriangle p := by
      rw [le_partDurfeeTriangle_iff, ← le_durfeeTriangle_iff, le_durfeeTriangle_iff_forall_rowLen]
      intro i hi; rw [rowLen_ofPartition_partOfList w hw hpos hsum]
      rcases i with _ | j
      · simp [w]; omega
      · have hj : j < k := by omega
        have hlen : j + 1 < w.length := by simp [w, descendingTail]; omega
        rw [List.getD_eq_getElem _ _ hlen]
        have htail : w[j + 1]'hlen =
            (descendingTail k)[j]'(by simp [descendingTail]; omega) := rfl
        rw [htail]; simp [descendingTail]
    exact hdur.trans ((maxRook_eq_partDurfeeTriangle p).symm.le.trans
      (Finset.le_sup (Finset.mem_univ p)))

@[simp]
theorem maxRookMax_one : maxRookMax 1 = 1 :=
  maxRookMax_eq_of_triNum_le_lt le_rfl (by rw [triNum_one]) (by simp [triNum_def])

/-- `maxRookMax` is monotone on `ℕ`. -/
theorem maxRookMax_mono : Monotone maxRookMax := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact le_rfl
    · obtain ⟨m, ⟨hm, hlo, hhi⟩, _⟩ := exists_unique_triNum_interval hb
      rw [maxRookMax_zero, maxRookMax_eq_of_triNum_le_lt hm hlo hhi]; exact hm
  · have hb : 1 ≤ b := ha.trans_le hab
    obtain ⟨m₁, ⟨hm₁, hlo₁, hhi₁⟩, _⟩ := exists_unique_triNum_interval ha
    obtain ⟨m₂, ⟨hm₂, hlo₂, hhi₂⟩, _⟩ := exists_unique_triNum_interval hb
    rw [maxRookMax_eq_of_triNum_le_lt hm₁ hlo₁ hhi₁,
      maxRookMax_eq_of_triNum_le_lt hm₂ hlo₂ hhi₂]
    by_contra! hgt; have htri := triNum_mono (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at htri; omega

private lemma maxRookMax_pred_of_eq_triNum {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (heq : n = triNum m) : maxRookMax (n - 1) = m - 1 := by
  have hm2 : 2 ≤ m := by
    by_contra! hlt; have hm1 : m = 1 := by omega
    subst hm1; simp at heq; omega
  have hsucc : triNum m = triNum (m - 1) + m := by
    have h := triNum_succ (m - 1); rwa [show m - 1 + 1 = m by omega] at h
  exact maxRookMax_eq_of_triNum_le_lt (by omega) (by omega)
    (by rw [show m - 1 + 1 = m by omega]; omega)

/-- Predicate asserting that `n` is a triangular number (`∃ m : ℕ, n = triNum m`). -/
def IsTriNum (n : ℕ) : Prop :=
  ∃ m : ℕ, n = triNum m

/-- Definitional characterization of `IsTriNum`. -/
theorem isTriNum_iff {n : ℕ} : IsTriNum n ↔ ∃ m : ℕ, n = triNum m :=
  Iff.rfl

instance instDecidableIsTriNum (n : ℕ) : Decidable (IsTriNum n) :=
  decidable_of_iff (∃ m ∈ Finset.range (n + 1), n = triNum m)
    ⟨fun ⟨m, _, hm⟩ ↦ isTriNum_iff.mpr ⟨m, hm⟩,
      fun h ↦ let ⟨m, hm⟩ := isTriNum_iff.mp h
        ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (by have := le_triNum_self m; omega)), hm⟩⟩

/-- Triangular jump formula (`ℕ` version): for `2 ≤ n`,
`maxRookMax n - maxRookMax (n - 1)` is `1` if `n` is a triangular number and `0` otherwise. -/
theorem maxRookMax_sub_pred_eq_nat {n : ℕ} (hn : 2 ≤ n) :
    maxRookMax n - maxRookMax (n - 1) = if IsTriNum n then 1 else 0 := by
  obtain ⟨m, ⟨hm, hlo, hhi⟩, _⟩ := exists_unique_triNum_interval (by omega : 1 ≤ n)
  rw [maxRookMax_eq_of_triNum_le_lt hm hlo hhi]
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have hex : IsTriNum n := isTriNum_iff.mpr ⟨m, heq.symm⟩
    rw [maxRookMax_pred_of_eq_triNum hn hm heq.symm, ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
    omega
  · have hpred : maxRookMax (n - 1) = m :=
      maxRookMax_eq_of_triNum_le_lt hm (by omega) (by omega)
    have hnot : ¬ IsTriNum n := fun h ↦ by
      obtain ⟨k, hk⟩ := isTriNum_iff.mp h
      rw [hk, triNum_lt_triNum_iff] at hlt hhi; omega
    rw [hpred, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.sub_self]

/-- Triangular jump formula: for `2 ≤ n`, `(maxRookMax n : ℤ) - maxRookMax (n - 1)` is `1` if `n`
is a triangular number and `0` otherwise. -/
theorem maxRookMax_sub_pred_eq {n : ℕ} (hn : 2 ≤ n) :
    (maxRookMax n : ℤ) - maxRookMax (n - 1) =
      if IsTriNum n then 1 else 0 := by
  have hle : maxRookMax (n - 1) ≤ maxRookMax n := maxRookMax_mono (Nat.sub_le n 1)
  have hnat := maxRookMax_sub_pred_eq_nat hn; split_ifs at hnat ⊢ <;> omega

private lemma maxRookMax_triNum_sub_pred (m : ℕ) (hm : 2 ≤ m) :
    (maxRookMax (triNum m) : ℤ) - maxRookMax (triNum m - 1) = 1 := by
  have h2 : 2 ≤ triNum m := (by simp [triNum_def] : 2 ≤ triNum 2).trans (triNum_mono hm)
  rw [maxRookMax_sub_pred_eq h2]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd (isTriNum_iff.mpr ⟨m, rfl⟩) h)

/-- `maxRookMaxSeries R`: the formal power series
$\sum_{n=0}^{\infty} F(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def maxRookMaxSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (maxRookMax n : R)

/-- Definitional unfolding of `maxRookMaxSeries`. -/
theorem maxRookMaxSeries_def (R : Type*) [Semiring R] :
    maxRookMaxSeries R = PowerSeries.mk fun n ↦ (maxRookMax n : R) := by
  rfl

@[simp]
theorem coeff_maxRookMaxSeries (R : Type*) [Semiring R] (n : ℕ) :
    (maxRookMaxSeries R).coeff n = (maxRookMax n : R) := by
  rw [maxRookMaxSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_maxRookMaxSeries (R : Type*) [Semiring R] :
    (maxRookMaxSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_maxRookMaxSeries,
    maxRookMax_zero, Nat.cast_one]

@[simp]
theorem map_maxRookMaxSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (maxRookMaxSeries R) = maxRookMaxSeries S := by
  ext n; simp

/-- Formal telescoping relation for `maxRookMaxSeries ℤ`: multiplying by `1 - X` isolates `1` and
the triangular-number exponents `triNum m` for `m ≥ 2`. -/
theorem one_sub_X_mul_maxRookMaxSeries :
    (1 - PowerSeries.X : ℤ⟦X⟧) * maxRookMaxSeries ℤ =
      PowerSeries.mk fun n ↦
        if n = 0 then 1 else if 2 ≤ n ∧ IsTriNum n then 1 else 0 := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  rcases n with _ | _ | k
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_maxRookMaxSeries, coeff_maxRookMaxSeries]
    simpa [show k + 2 - 1 = k + 1 by omega, show k + 2 ≠ 0 by omega,
      show 2 ≤ k + 2 by omega] using maxRookMax_sub_pred_eq (by omega : 2 ≤ k + 2)

private lemma norm_natCast_le_coe {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖((n + 1 : ℕ) : 𝕜)‖ = ‖(n : 𝕜) + 1‖ := by push_cast; rfl
      _ ≤ ‖(n : 𝕜)‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + 1 := by rw [norm_one]; linarith
      _ = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl

/-- Summability of $\sum_{n=0}^{\infty} F(n) q^n$ on $\lVert q \rVert < 1$ over any complete
normed field `𝕜`. -/
theorem summable_maxRookMax_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (maxRookMax n : 𝕜) * q ^ n := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖q‖ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa using hq)
  have h0 : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hdom : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ n :=
    (h1.add h0).congr fun n ↦ by push_cast; ring
  refine Summable.of_norm_bounded hdom fun n ↦ ?_; rw [norm_mul, norm_pow]
  have hF : maxRookMax n ≤ n + 1 := by
    rcases n with _ | n; · simp
    · exact (maxRookMax_le_self (by omega)).trans (Nat.le_succ _)
  exact mul_le_mul_of_nonneg_right
    ((norm_natCast_le_coe (maxRookMax n)).trans (by exact_mod_cast hF))
    (pow_nonneg (norm_nonneg q) n)

/-- Generating function for `maxRookMax`: for $\lVert q \rVert < 1$ in a complete normed field `𝕜`,
$\sum_{n=0}^{\infty} F(n) q^n = \frac{(q^2; q^2)_\infty (-q; q)_\infty - q}{1 - q}$. -/
theorem tsum_maxRookMax_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (maxRookMax n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) q - q) /
        (1 - q) := by
  let f : ℕ → 𝕜 := fun n ↦ (maxRookMax n : 𝕜) * q ^ n
  let g : ℕ → 𝕜 := fun n ↦ (maxRookMax n : 𝕜) * q ^ (n + 1)
  have hf : Summable f := summable_maxRookMax_mul_pow hq
  have hg : Summable g := by simpa [g, pow_succ', mul_left_comm] using hf.mul_left q
  have hf_shift : Summable (fun n : ℕ ↦ f (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have hfg : Summable (fun n : ℕ ↦ f (n + 1) - g n) := hf_shift.sub hg
  have hsplit : (∑' n : ℕ, f n) = 1 + ∑' n : ℕ, f (n + 1) := by
    simpa [f, maxRookMax_zero] using hf.tsum_eq_zero_add
  have hqmul : q * (∑' n : ℕ, f n) = ∑' n : ℕ, g n := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; dsimp only [f, g]; rw [pow_succ']; ring
  have hdiff : (1 - q) * (∑' n : ℕ, f n) = 1 + ∑' n : ℕ, (f (n + 1) - g n) := by
    calc (1 - q) * (∑' n : ℕ, f n) = (∑' n : ℕ, f n) - q * (∑' n : ℕ, f n) := by ring
      _ = 1 + (∑' n : ℕ, f (n + 1)) - ∑' n : ℕ, g n := by rw [hqmul, hsplit]
      _ = 1 + ∑' n : ℕ, (f (n + 1) - g n) := by rw [add_sub_assoc, hf_shift.tsum_sub hg]
  let e : ℕ → ℕ := fun m ↦ triNum (m + 2) - 1
  have he_tri : ∀ m : ℕ, e m + 1 = triNum (m + 2) := fun m ↦ by
    have h3 : 3 ≤ triNum (m + 2) :=
      (by simp [triNum_def] : 3 ≤ triNum 2).trans (triNum_mono (by omega))
    dsimp only [e]; omega
  have he_inj : Function.Injective e := fun a b hab ↦ by
    have h1 := congrArg (· + 1) hab; rw [he_tri a, he_tri b] at h1
    have h2 := triNum_strictMono.injective h1; omega
  have hterm : ∀ n : ℕ, f (n + 1) - g n =
      (((maxRookMax (n + 1) : ℤ) - (maxRookMax n : ℤ) : ℤ) : 𝕜) * q ^ (n + 1) := fun n ↦ by
    dsimp only [f, g]; push_cast; ring
  have h0 : ∀ n : ℕ, n ∉ Set.range e → f (n + 1) - g n = 0 := fun n hn ↦ by
    rw [hterm n]; rcases n with _ | k
    · simp
    · have hnot : ¬ IsTriNum (k + 2) := fun h ↦ by
        obtain ⟨m, hm⟩ := isTriNum_iff.mp h
        have hm2 : 2 ≤ m := by
          by_contra! hlt; rcases m with _ | m'
          · simp at hm
          · have hm0 : m' = 0 := by omega
            subst hm0; simp at hm
        refine hn ⟨m - 2, ?_⟩; dsimp only [e]; rw [show m - 2 + 2 = m by omega, ← hm]; omega
      have hsub := maxRookMax_sub_pred_eq (by omega : 2 ≤ k + 2)
      rw [show k + 2 - 1 = k + 1 by omega,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hsub
      rw [show k + 1 + 1 = k + 2 by omega, hsub, Int.cast_zero, zero_mul]
  have hsum_tri : (∑' n : ℕ, (f (n + 1) - g n)) = ∑' m : ℕ, q ^ (triNum (m + 2)) := by
    have hcomp : ((fun n : ℕ ↦ f (n + 1) - g n) ∘ e) = fun m : ℕ ↦ q ^ (triNum (m + 2)) := by
      ext m; dsimp only [Function.comp_def]; rw [hterm (e m), he_tri m]
      have hsub := maxRookMax_triNum_sub_pred (m + 2) (by omega)
      have he_sub : triNum (m + 2) - 1 = e m := rfl
      rw [he_sub] at hsub; rw [hsub, Int.cast_one, one_mul]
    rw [← hcomp]; exact (((he_inj.hasSum_iff h0).mpr hfg.hasSum).tsum_eq).symm
  have htri_summable : Summable fun m : ℕ ↦ q ^ (triNum m) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun m ↦ ?_
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_triNum_self m)
  have hgauss : (∑' m : ℕ, q ^ (triNum m)) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa [triNum_def] using QSeries.tsum_pow_tri_eq_qPochhammerInf hq
  have hsplit_tri : (∑' m : ℕ, q ^ (triNum m)) = 1 + q + ∑' m : ℕ, q ^ (triNum (m + 2)) := by
    rw [htri_summable.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr htri_summable).tsum_eq_zero_add]
    simp [add_assoc]
  have hne : 1 - q ≠ 0 := fun h0' ↦ by
    have hq1 : q = 1 := (sub_eq_zero.mp h0').symm
    rw [hq1, norm_one] at hq; exact lt_irrefl 1 hq
  refine eq_div_of_mul_eq hne ?_
  rw [mul_comm, hdiff, hsum_tri,
    mul_comm (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)), ← hgauss, hsplit_tri]
  ring

/-! ### Exact values, recurrence, and generating function of `R_2(n)` -/

/-- `R_2(n) = 0` for `n < 3`. -/
theorem rookPartCount_two_lt_three {n : ℕ} (hn : n < 3) : rookPartCount 2 n = 0 :=
  rookPartCount_eq_zero_of_lt_triNum (by simpa [triNum_def] using hn)

private abbrev isFamilyOne {n : ℕ} (p : Nat.Partition n) : Prop :=
  2 ≤ (YoungDiagram.ofPartition p).rowLen 0 ∧ (YoungDiagram.ofPartition p).rowLen 1 = 1

private abbrev isFamilyTwo {n : ℕ} (p : Nat.Partition n) : Prop :=
  (YoungDiagram.ofPartition p).rowLen 0 = 2 ∧ (YoungDiagram.ofPartition p).rowLen 1 = 2

private abbrev isFamilyThree {n : ℕ} (p : Nat.Partition n) : Prop :=
  3 ≤ (YoungDiagram.ofPartition p).rowLen 0 ∧ 2 ≤ (YoungDiagram.ofPartition p).rowLen 1 ∧
    (YoungDiagram.ofPartition p).rowLen 2 = 0

private lemma durfeeTriangle_eq_two_iff (μ : YoungDiagram) :
    durfeeTriangle μ = 2 ↔
      (2 ≤ μ.rowLen 0 ∧ μ.rowLen 1 = 1) ∨
      (μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 2) ∨
      (3 ≤ μ.rowLen 0 ∧ 2 ≤ μ.rowLen 1 ∧ μ.rowLen 2 = 0) := by
  have hanti : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by decide)
  constructor
  · intro hp
    have hge : ∀ i < 2, 2 - i ≤ μ.rowLen i := le_durfeeTriangle_iff_forall_rowLen.mp (by omega)
    have hnot : ¬ ∀ i < 3, 3 - i ≤ μ.rowLen i := by
      rw [← le_durfeeTriangle_iff_forall_rowLen]; omega
    push Not at hnot
    have h0 : 2 ≤ μ.rowLen 0 := hge 0 (by decide)
    have h1 : 1 ≤ μ.rowLen 1 := hge 1 (by decide)
    by_cases hr1 : μ.rowLen 1 = 1
    · exact Or.inl ⟨h0, hr1⟩
    · by_cases hr0 : μ.rowLen 0 = 2
      · exact Or.inr (Or.inl ⟨hr0, by omega⟩)
      · obtain ⟨i, hi, hlt⟩ := hnot
        have hi2 : i = 2 := by
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega
        subst hi2; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩) <;>
    · apply le_antisymm
      · by_contra! hgt; have h3 := le_durfeeTriangle_iff_forall_rowLen.mp hgt
        first
        | exact absurd (h3 1 (by decide)) (by omega)
        | exact absurd (h3 0 (by decide)) (by omega)
        | exact absurd (h3 2 (by decide)) (by omega)
      · rw [le_durfeeTriangle_iff_forall_rowLen]
        intro i hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega

private lemma partDurfeeTriangle_eq_two_iff {n : ℕ} (p : Nat.Partition n) :
    partDurfeeTriangle p = 2 ↔ isFamilyOne p ∨ isFamilyTwo p ∨ isFamilyThree p := by
  rw [partDurfeeTriangle_def]; exact durfeeTriangle_eq_two_iff (YoungDiagram.ofPartition p)

private lemma rookPartCount_two_split (n : ℕ) :
    rookPartCount 2 n =
      #{p : Nat.Partition n | isFamilyOne p} +
        #{p : Nat.Partition n | isFamilyTwo p} +
        #{p : Nat.Partition n | isFamilyThree p} := by
  rw [rookPartCount_eq_card_filter_partDurfeeTriangle]
  let S₁ := (Finset.univ : Finset (Nat.Partition n)).filter isFamilyOne
  let S₂ := (Finset.univ : Finset (Nat.Partition n)).filter isFamilyTwo
  let S₃ := (Finset.univ : Finset (Nat.Partition n)).filter isFamilyThree
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [S₁, S₂, Finset.mem_filter, isFamilyOne, isFamilyTwo] at hp1 hp2; omega
  have h123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun p hp12 hp3 ↦ by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter,
      isFamilyOne, isFamilyTwo, isFamilyThree] at hp12 hp3
    rcases hp12 with hp1 | hp2 <;> omega
  have heq : (Finset.univ : Finset (Nat.Partition n)).filter (fun p ↦ partDurfeeTriangle p = 2) =
      S₁ ∪ S₂ ∪ S₃ := by
    ext p; simp only [S₁, S₂, S₃, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rw [partDurfeeTriangle_eq_two_iff, or_assoc]
  rw [heq, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

private lemma familyOne_rowLens {n : ℕ} {p : Nat.Partition n} (hp : isFamilyOne p) :
    (YoungDiagram.ofPartition p).rowLen 0 ∈ Finset.Ico 2 n ∧
      (YoungDiagram.ofPartition p).rowLens =
        (YoungDiagram.ofPartition p).rowLen 0 ::
          List.replicate (n - (YoungDiagram.ofPartition p).rowLen 0) 1 := by
  dsimp only [isFamilyOne] at hp; set μ := YoungDiagram.ofPartition p
  have hcol : 2 ≤ μ.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hrow_ge : ∀ i < μ.colLen 0, i ≠ 0 → μ.rowLen i = 1 := fun i hi hi0 ↦ by
    have h1 : 1 ≤ μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have h2 : μ.rowLen i ≤ μ.rowLen 1 := μ.rowLen_anti 1 i (by omega); omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ le_rfl
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ μ.colLen 0)]
    at hsum
  have hico : ∑ i ∈ Finset.Ico 1 (μ.colLen 0), μ.rowLen i = μ.colLen 0 - 1 := by
    rw [Finset.sum_congr rfl fun i hi ↦ hrow_ge i (Finset.mem_Ico.mp hi).2
      (by have := (Finset.mem_Ico.mp hi).1; omega)]; simp [Nat.card_Ico]
  rw [hico] at hsum
  refine ⟨Finset.mem_Ico.mpr ⟨hp.1, by omega⟩, List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_⟩
  · rw [YoungDiagram.length_rowLens, List.length_cons, List.length_replicate]; omega
  · rw [YoungDiagram.get_rowLens]; rcases i with _ | j
    · simp
    · have hj : j + 1 < μ.colLen 0 := by rwa [YoungDiagram.length_rowLens] at hi1
      rw [hrow_ge (j + 1) hj (by omega)]; simp

private lemma card_familyOne (n : ℕ) :
    #{p : Nat.Partition n | isFamilyOne p} = n - 2 := by
  rw [← Nat.card_Ico 2 n]
  refine Finset.card_bij' (fun p _ ↦ (YoungDiagram.ofPartition p).rowLen 0)
    (fun a ha ↦
      let hw : (a :: List.replicate (n - a) 1).SortedGE := List.sortedGE_cons.mpr
        ⟨fun b hb ↦ by rw [List.mem_replicate] at hb; rw [Finset.mem_Ico] at ha; omega,
          List.sortedGE_iff_pairwise.mpr (List.pairwise_replicate.mpr (Or.inr le_rfl))⟩
      let hpos : ∀ x ∈ a :: List.replicate (n - a) 1, 0 < x := fun x hx ↦ by
        rw [List.mem_cons] at hx; rcases hx with rfl | hx
        · rw [Finset.mem_Ico] at ha; omega
        · rw [List.mem_replicate] at hx; omega
      let hsum : (a :: List.replicate (n - a) 1).sum = n := by
        rw [List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]
        rw [Finset.mem_Ico] at ha; omega
      partOfList (a :: List.replicate (n - a) 1) hw hpos hsum)
    (fun p hp ↦ (familyOne_rowLens (Finset.mem_filter.mp hp).2).1)
    (fun a ha ↦ by
      rw [Finset.mem_Ico] at ha; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [isFamilyOne]
      rw [rowLen_ofPartition_partOfList, rowLen_ofPartition_partOfList, List.getD_cons_zero,
        List.getD_eq_getElem _ _ (by simp; omega)]
      exact ⟨ha.1, by simp⟩)
    (fun p hp ↦ by
      symm; rw [eq_partOfList_iff_rowLens_eq]
      exact (familyOne_rowLens (Finset.mem_filter.mp hp).2).2)
    (fun a _ ↦ by dsimp only; rw [rowLen_ofPartition_partOfList]; simp)

private lemma count_two_replicate_one (m : ℕ) : (List.replicate m 1).count 2 = 0 := by
  simp [List.count_replicate]

private lemma familyTwo_rowLens {n : ℕ} {p : Nat.Partition n} (hp : isFamilyTwo p) :
    (YoungDiagram.ofPartition p).rowLens.count 2 ∈ Finset.Icc 2 (n / 2) ∧
      (YoungDiagram.ofPartition p).rowLens =
        List.replicate ((YoungDiagram.ofPartition p).rowLens.count 2) 2 ++
          List.replicate (n - 2 * (YoungDiagram.ofPartition p).rowLens.count 2) 1 := by
  dsimp only [isFamilyTwo] at hp; set μ := YoungDiagram.ofPartition p; set t := μ.colLen 1
  have hcol1 : 2 ≤ t :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hanti : t ≤ μ.colLen 0 := μ.colLen_anti 0 1 (by decide)
  have hrow2 : ∀ i < t, μ.rowLen i = 2 := fun i hi ↦ by
    have hge : 2 ≤ μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have hle : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i); omega
  have hrow1 : ∀ i, t ≤ i → i < μ.colLen 0 → μ.rowLen i = 1 := fun i hi1 hi0 ↦ by
    have hge : 1 ≤ μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi0)
    have hlt : ¬ 2 ≤ μ.rowLen i := fun h2 ↦ by
      have hm := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2); omega
    omega
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ le_rfl
  rw [YoungDiagram.card_ofPartition, ← Finset.sum_range_add_sum_Ico _ hanti] at hsum
  have s1 : ∑ i ∈ Finset.range t, μ.rowLen i = 2 * t := by
    rw [Finset.sum_congr rfl fun i hi ↦ hrow2 i (Finset.mem_range.mp hi)]; simp [mul_comm]
  have s2 : ∑ i ∈ Finset.Ico t (μ.colLen 0), μ.rowLen i = μ.colLen 0 - t := by
    rw [Finset.sum_congr rfl fun i hi ↦
      hrow1 i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2]; simp [Nat.card_Ico]
  rw [s1, s2] at hsum
  have hrl : μ.rowLens = List.replicate t 2 ++ List.replicate (n - 2 * t) 1 := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · rw [YoungDiagram.length_rowLens, List.length_append, List.length_replicate,
        List.length_replicate]; omega
    · rw [YoungDiagram.get_rowLens]
      have hi_lt : i < μ.colLen 0 := by rwa [YoungDiagram.length_rowLens] at hi1
      by_cases hit : i < t
      · rw [hrow2 i hit, List.getElem_append_left (by simp [hit])]; simp
      · rw [hrow1 i (by omega) hi_lt, List.getElem_append_right (by simp; omega)]; simp
  have hcnt : μ.rowLens.count 2 = t := by
    rw [hrl, List.count_append, count_two_replicate_one, add_zero, List.count_replicate]; simp
  rw [hcnt]; exact ⟨Finset.mem_Icc.mpr ⟨hcol1, by omega⟩, hrl⟩

private lemma card_familyTwo (n : ℕ) :
    #{p : Nat.Partition n | isFamilyTwo p} = n / 2 + 1 - 2 := by
  rw [← Nat.card_Icc 2 (n / 2)]
  refine Finset.card_bij' (fun p _ ↦ (YoungDiagram.ofPartition p).rowLens.count 2)
    (fun t ht ↦
      let hw : (List.replicate t 2 ++ List.replicate (n - 2 * t) 1).SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_append]
        exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
          List.pairwise_replicate.mpr (Or.inr le_rfl),
          fun a ha b hb ↦ by rw [List.mem_replicate] at ha hb; omega⟩
      let hpos : ∀ x ∈ List.replicate t 2 ++ List.replicate (n - 2 * t) 1, 0 < x := fun x hx ↦ by
        rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx; omega
      let hsum : (List.replicate t 2 ++ List.replicate (n - 2 * t) 1).sum = n := by
        rw [List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
        rw [Finset.mem_Icc] at ht; omega
      partOfList (List.replicate t 2 ++ List.replicate (n - 2 * t) 1) hw hpos hsum)
    (fun p hp ↦ (familyTwo_rowLens (Finset.mem_filter.mp hp).2).1)
    (fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [isFamilyTwo]
      rw [rowLen_ofPartition_partOfList, rowLen_ofPartition_partOfList,
        List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp)
    (fun p hp ↦ by
      symm; rw [eq_partOfList_iff_rowLens_eq]
      exact (familyTwo_rowLens (Finset.mem_filter.mp hp).2).2)
    (fun t _ ↦ by
      dsimp only; rw [rowLens_ofPartition_partOfList, List.count_append, count_two_replicate_one,
        add_zero, List.count_replicate]; simp)

private lemma familyThree_rowLens {n : ℕ} {p : Nat.Partition n} (hp : isFamilyThree p) :
    (YoungDiagram.ofPartition p).rowLen 1 ∈ (Finset.Icc 2 (n / 2)).filter (fun b ↦ 3 ≤ n - b) ∧
      (YoungDiagram.ofPartition p).rowLens =
        [n - (YoungDiagram.ofPartition p).rowLen 1, (YoungDiagram.ofPartition p).rowLen 1] := by
  dsimp only [isFamilyThree] at hp; set μ := YoungDiagram.ofPartition p
  have hcol2 : μ.colLen 0 = 2 := by
    apply le_antisymm
    · by_contra! hgt
      have hlen := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
      omega
    · exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hsum := YoungDiagram.card_eq_sum_range_rowLen μ hcol2.le
  rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hanti : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by decide)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.1, by omega⟩, by omega⟩,
    List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_⟩
  · rw [YoungDiagram.length_rowLens, hcol2]; rfl
  · rw [YoungDiagram.get_rowLens]; simp only [List.length_cons, List.length_nil] at hi2
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp; omega
    · simp

private lemma card_familyThree (n : ℕ) :
    #{p : Nat.Partition n | isFamilyThree p} =
      #((Finset.Icc 2 (n / 2)).filter fun b ↦ 3 ≤ n - b) := by
  refine Finset.card_bij' (fun p _ ↦ (YoungDiagram.ofPartition p).rowLen 1)
    (fun b hb ↦
      let hw : ([n - b, b] : List ℕ).SortedGE := by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb
        rw [List.sortedGE_cons, List.sortedGE_cons]
        exact ⟨fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; omega,
          fun _ hx ↦ by simp at hx, List.sortedGE_nil⟩
      let hpos : ∀ x ∈ ([n - b, b] : List ℕ), 0 < x := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb
        rw [List.mem_cons, List.mem_singleton] at hx; omega
      let hsum : ([n - b, b] : List ℕ).sum = n := by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb; simp; omega
      partOfList [n - b, b] hw hpos hsum)
    (fun p hp ↦ (familyThree_rowLens (Finset.mem_filter.mp hp).2).1)
    (fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [isFamilyThree]
      rw [rowLen_ofPartition_partOfList, rowLen_ofPartition_partOfList,
        rowLen_ofPartition_partOfList]; simp [hb.1.1, hb.2])
    (fun p hp ↦ by
      symm; rw [eq_partOfList_iff_rowLens_eq]
      exact (familyThree_rowLens (Finset.mem_filter.mp hp).2).2)
    (fun b _ ↦ by dsimp only; rw [rowLen_ofPartition_partOfList]; simp)

@[simp]
theorem rookPartCount_two_three : rookPartCount 2 3 = 1 := by
  rw [rookPartCount_two_split, card_familyOne, card_familyTwo, card_familyThree]
  have h3 : (Finset.Icc 2 (3 / 2)).filter (fun b ↦ 3 ≤ 3 - b) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun b hb ↦ by rw [Finset.mem_Icc] at hb; omega
  rw [h3, Finset.card_empty]

@[simp]
theorem rookPartCount_two_four : rookPartCount 2 4 = 3 := by
  rw [rookPartCount_two_split, card_familyOne, card_familyTwo, card_familyThree]
  have h3 : (Finset.Icc 2 (4 / 2)).filter (fun b ↦ 3 ≤ 4 - b) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun b hb ↦ by rw [Finset.mem_Icc] at hb; omega
  rw [h3, Finset.card_empty]

/-- Explicit formula for `rookPartCount 2 n`: for `4 < n`,
`rookPartCount 2 n = if Even n then 2 * n - 4 else 2 * n - 5`. -/
theorem rookPartCount_two_eq {n : ℕ} (hn : 4 < n) :
    rookPartCount 2 n = if Even n then 2 * n - 4 else 2 * n - 5 := by
  rw [rookPartCount_two_split, card_familyOne, card_familyTwo, card_familyThree]
  have hfilt : (Finset.Icc 2 (n / 2)).filter (fun b ↦ 3 ≤ n - b) = Finset.Icc 2 (n / 2) :=
    Finset.filter_eq_self.mpr fun b hb ↦ by rw [Finset.mem_Icc] at hb; omega
  rw [hfilt, Nat.card_Icc]; split_ifs with hev
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hev; omega
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev; omega

/-- Linear recurrence for `rookPartCount 2 n`: for `7 < n`,
`(rookPartCount 2 n : ℤ) = rookPartCount 2 (n - 1) + rookPartCount 2 (n - 2) -
rookPartCount 2 (n - 3)`. -/
theorem rookPartCount_two_rec {n : ℕ} (hn : 7 < n) :
    (rookPartCount 2 n : ℤ) =
      rookPartCount 2 (n - 1) + rookPartCount 2 (n - 2) - rookPartCount 2 (n - 3) := by
  rw [rookPartCount_two_eq (by omega), rookPartCount_two_eq (by omega),
    rookPartCount_two_eq (by omega), rookPartCount_two_eq (by omega)]
  have h1 : Even (n - 1) ↔ ¬ Even n := by rw [Nat.even_sub (by omega)]; simp
  have h2 : Even (n - 2) ↔ Even n := by rw [Nat.even_sub (by omega)]; simp
  have h3 : Even (n - 3) ↔ ¬ Even n := by
    rw [Nat.even_sub (by omega)]; simp [show ¬ Even 3 by decide]
  simp only [h1, h2, h3]; split_ifs <;> omega

private lemma rookPartCount_two_five : rookPartCount 2 5 = 5 := by
  rw [rookPartCount_two_eq (by decide)]; decide

private lemma rookPartCount_two_six : rookPartCount 2 6 = 8 := by
  rw [rookPartCount_two_eq (by decide)]; decide

private lemma rookPartCount_two_seven : rookPartCount 2 7 = 9 := by
  rw [rookPartCount_two_eq (by decide)]; decide

/-- Formal rational-function identity for $\mathscr{F}_2$:
`rookPartSeries ℤ 2 * ((1 - X) ^ 2 * (1 + X)) = X ^ 3 * (1 + 2 * X + X ^ 2 + X ^ 3 - X ^ 4)`. -/
theorem rookPartSeries_two_mul_denom :
    rookPartSeries ℤ 2 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) =
      PowerSeries.X ^ 3 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
        PowerSeries.X ^ 3 - PowerSeries.X ^ 4) := by
  ext n; let f : PowerSeries ℤ := rookPartSeries ℤ 2
  have hlhs : f * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) =
      f - PowerSeries.X ^ 1 * f - PowerSeries.X ^ 2 * f + PowerSeries.X ^ 3 * f := by ring
  have hrhs : (PowerSeries.X ^ 3 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
      PowerSeries.X ^ 3 - PowerSeries.X ^ 4) : ℤ⟦X⟧) =
      PowerSeries.X ^ 3 + PowerSeries.C 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 +
        PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from rfl]; ring
  change (f * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X))).coeff n = _
  rw [hlhs, hrhs]
  simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul_X_pow]
  have hc : ∀ k : ℕ, f.coeff k = (rookPartCount 2 k : ℤ) :=
    fun k ↦ coeff_rookPartSeries_of_one_le ℤ (by decide) k
  by_cases hn : n < 8
  · interval_cases n <;> simp [hc, rookPartCount_two_lt_three, rookPartCount_two_three,
      rookPartCount_two_four, rookPartCount_two_five, rookPartCount_two_six,
      rookPartCount_two_seven]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 8 ≤ n)
    simp only [show 1 ≤ k + 8 by omega, show 2 ≤ k + 8 by omega, show 3 ≤ k + 8 by omega,
      ↓reduceIte, hc, show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
      show k + 8 - 3 = k + 5 by omega, show k + 8 ≠ 3 by omega, show k + 8 ≠ 4 by omega,
      show k + 8 ≠ 5 by omega, show k + 8 ≠ 6 by omega, show k + 8 ≠ 7 by omega]
    have hrec := rookPartCount_two_rec (by omega : 7 < k + 8)
    simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
      show k + 8 - 3 = k + 5 by omega] at hrec; omega

private lemma rookPartCount_two_le_two_mul (n : ℕ) : rookPartCount 2 n ≤ 2 * n := by
  by_cases hn3 : n < 3
  · rw [rookPartCount_two_lt_three hn3]; omega
  · by_cases hn4 : n ≤ 4
    · rcases (by omega : n = 3 ∨ n = 4) with rfl | rfl
      · rw [rookPartCount_two_three]; omega
      · rw [rookPartCount_two_four]; omega
    · rw [rookPartCount_two_eq (by omega)]; split_ifs <;> omega

/-- Summability of $\sum_{n=0}^{\infty} R_2(n) q^n$ on $\lVert q \rVert < 1$ over any complete
normed field `𝕜`. -/
theorem summable_rookPartCount_two_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 2 n : 𝕜) * q ^ n := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖q‖ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by simpa using hq)
  refine Summable.of_norm_bounded (h1.mul_left 2) fun n ↦ ?_; rw [norm_mul, norm_pow]
  have hR : ‖(rookPartCount 2 n : 𝕜)‖ ≤ 2 * (n : ℝ) :=
    (norm_natCast_le_coe (rookPartCount 2 n)).trans
      (by exact_mod_cast rookPartCount_two_le_two_mul n)
  calc ‖(rookPartCount 2 n : 𝕜)‖ * ‖q‖ ^ n ≤ 2 * (n : ℝ) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right hR (pow_nonneg (norm_nonneg q) n)
    _ = 2 * ((n : ℝ) * ‖q‖ ^ n) := by ring

/-- Summability of $\sum_{n=0}^{\infty} R_2(n+1) q^{n+1}$ on $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem summable_rookPartCount_two_succ_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 2 (n + 1) : 𝕜) * q ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (rookPartCount 2 n : 𝕜) * q ^ n) 1).mpr
    (summable_rookPartCount_two_mul_pow hq)

private lemma rookPartCount_two_prefix_sum {𝕜 : Type*} [CommRing 𝕜] (q : 𝕜) :
    ∑ n ∈ Finset.range 5,
      ((rookPartCount 2 (n + 3) : 𝕜) * q ^ (n + 3) - q * ((rookPartCount 2 (n + 2) : 𝕜) *
        q ^ (n + 2)) - q ^ 2 * ((rookPartCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) +
        q ^ 3 * ((rookPartCount 2 n : 𝕜) * q ^ n)) =
      q ^ 3 * (1 + 2 * q + q ^ 2 + q ^ 3 - q ^ 4) := by
  have hR0 : rookPartCount 2 0 = 0 := rookPartCount_two_lt_three (by decide)
  have hR1 : rookPartCount 2 1 = 0 := rookPartCount_two_lt_three (by decide)
  have hR2 : rookPartCount 2 2 = 0 := rookPartCount_two_lt_three (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hR0, hR1, hR2, rookPartCount_two_three, rookPartCount_two_four, rookPartCount_two_five,
    rookPartCount_two_six, rookPartCount_two_seven]
  norm_num; ring

/-- Analytic generating function (`ℕ`-indexed) for `rookPartCount 2 n`: for `‖q‖ < 1` in a
complete normed field `𝕜`,
`∑' n : ℕ, (rookPartCount 2 n : 𝕜) * q ^ n = q ^ 3 * (1 + 2 * q + q ^ 2 + q ^ 3 - q ^ 4) /
((1 - q) ^ 2 * (1 + q))`. -/
theorem tsum_rookPartCount_two_nat_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 2 n : 𝕜) * q ^ n) =
      q ^ 3 * (1 + 2 * q + q ^ 2 + q ^ 3 - q ^ 4) / ((1 - q) ^ 2 * (1 + q)) := by
  let f : ℕ → 𝕜 := fun n ↦ (rookPartCount 2 n : 𝕜) * q ^ n
  have hf0 : Summable f := summable_rookPartCount_two_mul_pow hq
  have hf1 : Summable (fun n ↦ f (n + 1)) := (summable_nat_add_iff (f := f) 1).mpr hf0
  have hf2 : Summable (fun n ↦ f (n + 2)) := (summable_nat_add_iff (f := f) 2).mpr hf0
  have hf3 : Summable (fun n ↦ f (n + 3)) := (summable_nat_add_iff (f := f) 3).mpr hf0
  have hz : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 := by simp [f, rookPartCount_two_lt_three]
  have hS0 : (∑' n, f n) = ∑' n, f (n + 3) := by
    rw [hf0.tsum_eq_zero_add, hf1.tsum_eq_zero_add, hf2.tsum_eq_zero_add,
      hz.1, hz.2.1, hz.2.2]; ring
  have hS1 : q * (∑' n, f n) = ∑' n, q * f (n + 2) := by
    rw [hf0.tsum_eq_zero_add, hf1.tsum_eq_zero_add, hz.1, hz.2.1, zero_add, zero_add,
      tsum_mul_left]
  have hS2 : q ^ 2 * (∑' n, f n) = ∑' n, q ^ 2 * f (n + 1) := by
    rw [hf0.tsum_eq_zero_add, hz.1, zero_add, tsum_mul_left]
  have hS3 : q ^ 3 * (∑' n, f n) = ∑' n, q ^ 3 * f n := tsum_mul_left.symm
  have hq1 : Summable (fun n ↦ q * f (n + 2)) := hf2.mul_left q
  have hq2 : Summable (fun n ↦ q ^ 2 * f (n + 1)) := hf1.mul_left (q ^ 2)
  have hq3 : Summable (fun n ↦ q ^ 3 * f n) := hf0.mul_left (q ^ 3)
  have hcomb : ((1 - q) ^ 2 * (1 + q)) * (∑' n, f n) =
      ∑' n : ℕ, (f (n + 3) - q * f (n + 2) - q ^ 2 * f (n + 1) + q ^ 3 * f n) := by
    calc ((1 - q) ^ 2 * (1 + q)) * (∑' n, f n)
        = (∑' n, f n) - q * (∑' n, f n) - q ^ 2 * (∑' n, f n) + q ^ 3 * (∑' n, f n) := by ring
      _ = (∑' n, f (n + 3)) - (∑' n, q * f (n + 2)) - (∑' n, q ^ 2 * f (n + 1)) +
            (∑' n, q ^ 3 * f n) := by rw [hS3, hS2, hS1, hS0]
      _ = ∑' n : ℕ, (f (n + 3) - q * f (n + 2) - q ^ 2 * f (n + 1) + q ^ 3 * f n) := by
          rw [← hf3.tsum_sub hq1, ← (hf3.sub hq1).tsum_sub hq2,
            ← ((hf3.sub hq1).sub hq2).tsum_add hq3]
  have hvanish : ∀ n ∉ Finset.range 5,
      f (n + 3) - q * f (n + 2) - q ^ 2 * f (n + 1) + q ^ 3 * f n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    have hrec := rookPartCount_two_rec (by omega : 7 < n + 3)
    simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega] at hrec
    have hrec_k : ((rookPartCount 2 (n + 3) : 𝕜) - (rookPartCount 2 (n + 2) : 𝕜) -
        (rookPartCount 2 (n + 1) : 𝕜) + (rookPartCount 2 n : 𝕜)) = 0 := by
      have hz' : ((rookPartCount 2 (n + 3) : ℤ) - rookPartCount 2 (n + 2) -
          rookPartCount 2 (n + 1) + rookPartCount 2 n) = 0 := by omega
      simpa using congrArg (Int.cast (R := 𝕜)) hz'
    calc f (n + 3) - q * f (n + 2) - q ^ 2 * f (n + 1) + q ^ 3 * f n
        = ((rookPartCount 2 (n + 3) : 𝕜) - (rookPartCount 2 (n + 2) : 𝕜) -
            (rookPartCount 2 (n + 1) : 𝕜) + (rookPartCount 2 n : 𝕜)) * q ^ (n + 3) := by
          dsimp only [f]
          rw [show n + 3 = (n + 2) + 1 by omega, show n + 2 = (n + 1) + 1 by omega]; ring
      _ = 0 := by rw [hrec_k, zero_mul]
  have hden : (1 - q) ^ 2 * (1 + q) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 ?_) ?_
    · intro h0; have h1 : q = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hq; exact lt_irrefl 1 hq
    · intro h0; have h1 : q = -1 := eq_neg_of_add_eq_zero_right h0
      rw [h1, norm_neg, norm_one] at hq; exact lt_irrefl 1 hq
  refine eq_div_of_mul_eq hden ?_
  rw [mul_comm, hcomb, tsum_eq_sum hvanish]
  exact rookPartCount_two_prefix_sum q

/-- Analytic generating function (`n ≥ 1`) for `rookPartCount 2 n`: for `‖q‖ < 1` in a
complete normed field `𝕜`,
`∑' n : ℕ, (rookPartCount 2 (n + 1) : 𝕜) * q ^ (n + 1) =
q ^ 3 * (1 + 2 * q + q ^ 2 + q ^ 3 - q ^ 4) / ((1 - q) ^ 2 * (1 + q))`. -/
theorem tsum_rookPartCount_two_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 2 (n + 1) : 𝕜) * q ^ (n + 1)) =
      q ^ 3 * (1 + 2 * q + q ^ 2 + q ^ 3 - q ^ 4) / ((1 - q) ^ 2 * (1 + q)) := by
  have hsplit := (summable_rookPartCount_two_mul_pow hq).tsum_eq_zero_add
  rw [rookPartCount_two_lt_three (by decide), Nat.cast_zero, zero_mul, zero_add] at hsplit
  rw [← hsplit]
  exact tsum_rookPartCount_two_nat_eq hq

end Papers.arxiv_2507_20260
