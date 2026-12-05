module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.SingleMutations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Differences, Mutation Types, and Mutation $f$-Polynomials

Formalization of the symmetric difference characterization
$\mathcal{F}(W) \triangle \mathcal{F}(V)$, mutation types $(j, k) \equiv (r - j, n - r - k)$,
pointed bounds $1 \le j < r$, simplicial cell face polynomials $f_\sigma, f_{-\sigma}, f_\tau,
f_{-\tau}$, and the mutation difference formula (`lem:mutation`, `eq:f-g-mutation`) from
Streltsova–Wagner (`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `isMutationCell_mem_diff_iff`: full characterization of $\mathcal{F}(W) \triangle
  \mathcal{F}(V)$ across a single mutation.
- `IsMutationOfType`, `isMutationOfType_def`, `IsMutationOfType.bounds`,
  `IsMutationOfType.flip_cell`, `IsMutationOfType.symm`,
  `IsMutationOfType.j_ne_zero_of_isPointed`: mutation type $(j, k)$, symmetries, and pointed bounds
  $1 \le j < r$.
- `simplicialCellFaces`, `simplicialCellFaces_def`, `mem_simplicialCellFaces_iff`,
  `simplicialCellPoly`, `simplicialCellPoly_def`, `simplicialCellPoly_eq`,
  `disjoint_simplicialCellFaces_neg`: face finsets and closed-form cell polynomials.
- `fPoly_sub_of_isMutationOfType`: mutation $f$-polynomial difference (`lem:mutation`,
  `eq:f-g-mutation`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 3.1 (`sec:g-pair`, L561–583): `isMutationCell_mem_diff_iff`, `IsMutationOfType`,
  `simplicialCellFaces`, `simplicialCellPoly`, `simplicialCellPoly_eq`,
  `fPoly_sub_of_isMutationOfType`.
- Section 4 (`sec:g-space`, L736–738): `IsMutationOfType.j_ne_zero_of_isPointed`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Symmetric Difference Characterization Across a Single Mutation -/

section SymmetricDifference

private lemma simplicialCellPred_of_mem_dissectionPatterns_factored {n r : ℕ}
    {V : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    {R : Finset (Fin n)} (hR : R.card = r) {Z : Fin n → SignType} (hZ0 : ∀ i, Z i ≠ 0)
    (hfac : ∀ a : Fin r, ∀ k ∉ R,
      SignType.sign (cramerCoeff V R hR a k) = Z (R.orderEmbOfFin hR a) * Z k)
    {F : Fin n → SignType} (hF : F ∈ dissectionPatterns V)
    (hFR : ∀ i ∈ R, F i = Z i ∨ F i = 0) :
    simplicialCellPred R Z F := by
  have hne : ∃ i ∈ R, F i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : R ⊆ Finset.univ.filter fun i : Fin n ↦ F i = 0 :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
    have hcard := Finset.card_le_card hsub
    rw [hR, ← zeroCount_def] at hcard
    exact not_lt_of_ge hcard (zeroCount_lt_of_mem_dissectionPatterns hV hF)
  refine (simplicialCellPred_def R Z F).mpr ⟨hFR, hne, fun k hkR ↦ ?_⟩
  obtain ⟨u, _, hFu⟩ := (mem_dissectionPatterns_iff V F).mp hF
  obtain ⟨i₀, hi₀R, hi₀_ne⟩ := hne
  let a₀ : Fin r := (R.orderIsoOfFin hR).symm ⟨i₀, hi₀R⟩
  have ha₀_emb : R.orderEmbOfFin hR a₀ = i₀ :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨i₀, hi₀R⟩)
  have hVk := sum_cramerCoeff_smul hV hR k
  have hdot_k : u ⬝ᵥ V k =
      ∑ a : Fin r, cramerCoeff V R hR a k * (u ⬝ᵥ V (R.orderEmbOfFin hR a)) := by
    conv_lhs => rw [← hVk]
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  rw [hFu k, hdot_k]
  refine sign_sum_of_same_sign Finset.univ (hZ0 k) (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
  · have ha_mem : R.orderEmbOfFin hR a ∈ R := Finset.orderEmbOfFin_mem R hR a
    rcases hFR _ ha_mem with hFZ | hF0
    · right
      have hsg : SignType.sign (u ⬝ᵥ V (R.orderEmbOfFin hR a)) = Z (R.orderEmbOfFin hR a) := by
        rw [← hFu _, hFZ]
      rw [sign_mul, hfac a k hkR, hsg]
      have hsq : Z (R.orderEmbOfFin hR a) * Z (R.orderEmbOfFin hR a) = 1 :=
        sign_sq_eq_one (hZ0 _)
      calc Z (R.orderEmbOfFin hR a) * Z k * Z (R.orderEmbOfFin hR a)
          = (Z (R.orderEmbOfFin hR a) * Z (R.orderEmbOfFin hR a)) * Z k := by ac_rfl
        _ = Z k := by rw [hsq, one_mul]
    · left
      have hu0 : u ⬝ᵥ V (R.orderEmbOfFin hR a) = 0 :=
        sign_eq_zero_iff.mp ((hFu _).symm.trans hF0)
      simp [hu0]
  · refine mul_ne_zero (cramerCoeff_ne_zero hV hR a₀ hkR) fun h0 ↦ hi₀_ne ?_
    rw [← ha₀_emb, hFu _, h0, sign_zero]

private lemma notMem_dissectionPatterns_of_simplicialCellPred {n r : ℕ}
    {V W : Fin n → Fin r → ℝ} (hr_lt : r < n) {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V W R hR) {Y : Fin n → SignType} (hY : IsMutationCell V W R Y)
    {F : Fin n → SignType} (hpred : simplicialCellPred R Y F) :
    F ∉ dissectionPatterns V := by
  intro hFV
  have hmut' := (isSingleMutation_def _ _ _ _).mp hmut
  have hY' := (isMutationCell_def _ _ _ _).mp hY
  have hpred' := (simplicialCellPred_def _ _ _).mp hpred
  obtain ⟨k, hk⟩ := (Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin, hR]; omega) :
    Rᶜ.Nonempty)
  have hkR : k ∉ R := Finset.mem_compl.mp hk
  obtain ⟨u, _, hFu⟩ := (mem_dissectionPatterns_iff V F).mp hFV
  obtain ⟨i₀, hi₀R, hi₀_ne⟩ := hpred'.2.1
  let a₀ : Fin r := (R.orderIsoOfFin hR).symm ⟨i₀, hi₀R⟩
  have ha₀_emb : R.orderEmbOfFin hR a₀ = i₀ :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨i₀, hi₀R⟩)
  have hVk := sum_cramerCoeff_smul hmut'.1 hR k
  have hdot_k : u ⬝ᵥ V k =
      ∑ a : Fin r, cramerCoeff V R hR a k * (u ⬝ᵥ V (R.orderEmbOfFin hR a)) := by
    conv_lhs => rw [← hVk]
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  have hsign_sum : SignType.sign (u ⬝ᵥ V k) = -Y k := by
    rw [hdot_k]
    refine sign_sum_of_same_sign Finset.univ
      (fun h ↦ hY'.1 k (by simpa using congrArg (-·) h)) (fun a _ ↦ ?_)
      ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · have ha_mem : R.orderEmbOfFin hR a ∈ R := Finset.orderEmbOfFin_mem R hR a
      rcases hpred'.1 _ ha_mem with hFY | hF0
      · right
        have hsg : SignType.sign (u ⬝ᵥ V (R.orderEmbOfFin hR a)) =
            Y (R.orderEmbOfFin hR a) := by rw [← hFu _, hFY]
        rw [sign_mul, (sign_cramerCoeff_of_isMutationCell hmut hY a hkR).2, hsg]
        have hsq : Y (R.orderEmbOfFin hR a) * Y (R.orderEmbOfFin hR a) = 1 :=
          sign_sq_eq_one (hY'.1 _)
        calc -(Y (R.orderEmbOfFin hR a) * Y k) * Y (R.orderEmbOfFin hR a)
            = -((Y (R.orderEmbOfFin hR a) * Y (R.orderEmbOfFin hR a)) * Y k) := by
                rw [neg_mul]; congr 1; ac_rfl
          _ = -Y k := by rw [hsq, one_mul]
      · left
        have hu0 : u ⬝ᵥ V (R.orderEmbOfFin hR a) = 0 :=
          sign_eq_zero_iff.mp ((hFu _).symm.trans hF0)
        simp [hu0]
    · refine mul_ne_zero (cramerCoeff_ne_zero hmut'.1 hR a₀ hkR) fun h0 ↦ hi₀_ne ?_
      rw [← ha₀_emb, hFu _, h0, sign_zero]
  have hFk : F k = Y k := hpred'.2.2 k hkR
  rw [hFu k, hsign_sum] at hFk
  exact (hY'.1 k) (SignType.self_eq_neg_iff.mp hFk.symm)

private lemma isMutationCell_mem_diff_iff_left {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V W R hR) {Y : Fin n → SignType} (hY : IsMutationCell V W R Y)
    (F : Fin n → SignType) :
    F ∈ dissectionPatterns W ∧ F ∉ dissectionPatterns V ↔
      r < n ∧ (simplicialCellPred R Y F ∨ simplicialCellPred R (-Y) F) := by
  classical
  have hmut' := (isSingleMutation_def _ _ _ _).mp hmut
  have hY' := (isMutationCell_def _ _ _ _).mp hY
  constructor
  · rintro ⟨hFW, hFV⟩
    have hr_lt : r < n := by
      by_contra hge
      have heq : n = r := by omega
      subst heq
      have hF0 : F ≠ 0 := ((mem_dissectionPatterns_iff_linearCovectors hrn hmut'.2.1 F).mp hFW).2
      exact hFV ((mem_dissectionPatterns_of_card_eq hmut'.1 F).mpr hF0)
    refine ⟨hr_lt, ?_⟩
    have hF0 : F ≠ 0 := ((mem_dissectionPatterns_iff_linearCovectors hrn hmut'.2.1 F).mp hFW).2
    obtain ⟨G, hGV, hFG⟩ :=
      (not_mem_dissectionPatterns_iff_exists_dependency hr_lt hmut'.1 F).mp hFV
    have hG0 : G ≠ 0 := fun h0 ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hF0
      exact hi₀ (by rw [← (signLe_def F G).mp hFG i₀ hi₀, h0, Pi.zero_apply])
    have hex_bad : ∃ j₀ : Fin n, G j₀ ≠ 0 ∧
        ¬ ∃ C ∈ dependencyPatterns W, SignLe C G ∧ C j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hGW : G ∈ dependencyPatterns W := mem_dependencyPatterns_of_forall_signLe hG0 hall
      exact ((not_mem_dissectionPatterns_iff_exists_dependency hr_lt hmut'.2.1 F).mpr
        ⟨G, hGW, hFG⟩) hFW
    obtain ⟨j₀, hj₀, hnoW⟩ := hex_bad
    obtain ⟨C, hCV, hCcard, hCG, hCj₀⟩ :=
      exists_circuit_signLe_of_mem_dependencyPatterns hrn hmut'.1 hGV hj₀
    have hCW : C ∉ dependencyPatterns W := fun hmem ↦ hnoW ⟨C, hmem, hCG, hCj₀⟩
    have hnot_agree : ¬ ∀ (R' : Finset (Fin n)) (hR' : R'.card = r),
        (∀ i ∈ R', C i ≠ 0) →
        SignType.sign (minorDet W R' hR') = SignType.sign (minorDet V R' hR') :=
      fun hagree ↦ hCW (circuit_mem_of_minorSign_agree_on_subsets hmut'.1 hCV hCcard hagree)
    push Not at hnot_agree
    obtain ⟨R', hR', hCR', hdiff⟩ := hnot_agree
    have hRR' : R' = R := by
      by_contra hne
      exact hdiff (hmut'.2.2.2 R' hR' hne)
    have hCR : ∀ i ∈ R, C i ≠ 0 := hRR' ▸ hCR'
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ C i ≠ 0
    have hRS : R ⊆ S := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCR i hi⟩
    have hdiff_card : (S \ R).card = 1 := by
      rw [Finset.card_sdiff_of_subset hRS]
      rw [suppCard_def] at hCcard
      have hSc : S.card = r + 1 := hCcard
      rw [hSc, hR]; omega
    obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hk₀_mem : k₀ ∈ S \ R := hk₀_eq ▸ Finset.mem_singleton_self k₀
    have hk₀S : k₀ ∈ S := (Finset.mem_sdiff.mp hk₀_mem).1
    have hk₀R : k₀ ∉ R := (Finset.mem_sdiff.mp hk₀_mem).2
    have hS_ins : S = insert k₀ R := by
      ext i
      rw [Finset.mem_insert]
      constructor
      · intro hi
        by_cases hiR : i ∈ R
        · right; exact hiR
        · left
          have hiSR : i ∈ S \ R := Finset.mem_sdiff.mpr ⟨hi, hiR⟩
          rw [hk₀_eq, Finset.mem_singleton] at hiSR
          exact hiSR
      · rintro (rfl | hiR)
        · exact hk₀S
        · exact hRS hiR
    obtain ⟨c, _, hcsum, hCc⟩ := (mem_dependencyPatterns_iff V C).mp hCV
    have hsupp : ∀ i ∉ insert k₀ R, c i = 0 := fun i hi ↦ by
      rw [← hS_ins] at hi
      have hCi : C i = 0 := by simpa [S] using hi
      exact sign_eq_zero_iff.mp ((hCc i).symm.trans hCi)
    have hck₀ : c k₀ ≠ 0 := fun h ↦ (Finset.mem_filter.mp hk₀S).2 (by simp [hCc k₀, h])
    have hCk₀_ne : C k₀ ≠ 0 := (Finset.mem_filter.mp hk₀S).2
    let δ : SignType := C k₀ * Y k₀
    have hδ_ne : δ ≠ 0 := mul_ne_zero hCk₀_ne (hY'.1 k₀)
    have hC_on_R : ∀ i ∈ R, C i = δ * Y i := fun i hi ↦ by
      let a : Fin r := (R.orderIsoOfFin hR).symm ⟨i, hi⟩
      have ha_emb : R.orderEmbOfFin hR a = i :=
        congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨i, hi⟩)
      have huniq := cramerDep_unique hmut'.1 hR hk₀R hcsum hsupp i
      have hcr_eq : cramerDep V R hR k₀ i = -(cramerCoeff V R hR a k₀ * minorDet V R hR) := by
        have hine : i ≠ k₀ := fun h ↦ hk₀R (h ▸ hi)
        rw [cramerDep_of_mem V R hR hine hi, cramerCoeff_def]
        have hdetV : minorDet V R hR ≠ 0 :=
          (inGeneralPosition_iff_minorDet_ne_zero V).mp hmut'.1 R hR
        rw [div_mul_cancel₀ _ hdetV]
      have hdetV : minorDet V R hR ≠ 0 :=
        (inGeneralPosition_iff_minorDet_ne_zero V).mp hmut'.1 R hR
      have hsign_eq : SignType.sign (minorDet V R hR) * SignType.sign (c i) =
          SignType.sign (c k₀) * (-SignType.sign (cramerCoeff V R hR a k₀) *
            SignType.sign (minorDet V R hR)) := by
        rw [← sign_mul, huniq, hcr_eq, sign_mul, sign_neg_real, sign_mul, neg_mul]
      have hsq : SignType.sign (minorDet V R hR) * SignType.sign (minorDet V R hR) = 1 :=
        sign_sq_eq_one (sign_ne_zero.mpr hdetV)
      have hci_sign : SignType.sign (c i) =
          SignType.sign (c k₀) * (-SignType.sign (cramerCoeff V R hR a k₀)) := by
        have hm := congrArg (SignType.sign (minorDet V R hR) * ·) hsign_eq
        calc SignType.sign (c i)
            = (SignType.sign (minorDet V R hR) * SignType.sign (minorDet V R hR)) *
                SignType.sign (c i) := by rw [hsq, one_mul]
          _ = SignType.sign (minorDet V R hR) *
                (SignType.sign (minorDet V R hR) * SignType.sign (c i)) := by ac_rfl
          _ = SignType.sign (minorDet V R hR) *
                (SignType.sign (c k₀) * (-SignType.sign (cramerCoeff V R hR a k₀) *
                  SignType.sign (minorDet V R hR))) := hm
          _ = (SignType.sign (minorDet V R hR) * SignType.sign (minorDet V R hR)) *
                (SignType.sign (c k₀) * (-SignType.sign (cramerCoeff V R hR a k₀))) := by ac_rfl
          _ = SignType.sign (c k₀) * (-SignType.sign (cramerCoeff V R hR a k₀)) := by
                rw [hsq, one_mul]
      have hcrV := (sign_cramerCoeff_of_isMutationCell hmut hY a hk₀R).2
      rw [ha_emb] at hcrV
      rw [hCc i, hci_sign, ← hCc k₀, hcrV, neg_neg]
      dsimp only [δ]; ac_rfl
    have hfacW : ∀ a : Fin r, ∀ k ∉ R,
        SignType.sign (cramerCoeff W R hR a k) = (δ • Y) (R.orderEmbOfFin hR a) * (δ • Y) k := by
      intro a k hk
      have hsq : δ * δ = 1 := sign_sq_eq_one hδ_ne
      rw [(sign_cramerCoeff_of_isMutationCell hmut hY a hk).1]
      change _ = (δ * Y (R.orderEmbOfFin hR a)) * (δ * Y k)
      calc Y (R.orderEmbOfFin hR a) * Y k
          = (δ * δ) * (Y (R.orderEmbOfFin hR a) * Y k) := by rw [hsq, one_mul]
        _ = (δ * Y (R.orderEmbOfFin hR a)) * (δ * Y k) := by ac_rfl
    have hFR_δ : ∀ i ∈ R, F i = (δ • Y) i ∨ F i = 0 := fun i hi ↦ by
      by_cases hFi : F i = 0
      · exact Or.inr hFi
      · left
        have hFG_i : G i = F i := (signLe_def F G).mp hFG i hFi
        have hCG_i : G i = C i := (signLe_def C G).mp hCG i (hCR i hi)
        rw [← hFG_i, hCG_i, hC_on_R i hi]
        rfl
    have hδY0 : ∀ i : Fin n, (δ • Y) i ≠ 0 := fun i ↦ by
      change δ * Y i ≠ 0; exact mul_ne_zero hδ_ne (hY'.1 i)
    have hpred := simplicialCellPred_of_mem_dissectionPatterns_factored hmut'.2.1 hR hδY0 hfacW hFW
      hFR_δ
    cases hδ_val : δ with
    | zero => exact (hδ_ne hδ_val).elim
    | pos =>
      left
      have hYeq : δ • Y = Y := by
        ext i; change δ * Y i = Y i; rw [hδ_val, SignType.pos_eq_one, one_mul]
      rwa [← hYeq]
    | neg =>
      right
      have hYeq : δ • Y = -Y := by
        ext i; change δ * Y i = -Y i; rw [hδ_val, SignType.neg_eq_neg_one, neg_one_mul]
      rwa [← hYeq]
  · rintro ⟨hr_lt, hpred | hpred⟩
    · have hpred' := (simplicialCellPred_def R Y F).mp hpred
      exact ⟨hY'.2.1 F hpred'.1 hpred'.2.1 hpred'.2.2,
        notMem_dissectionPatterns_of_simplicialCellPred hr_lt hmut hY hpred⟩
    · have hpred_neg : simplicialCellPred R Y (-F) :=
        (simplicialCellPred_neg_neg R Y F).mpr hpred
      have hpred_neg' := (simplicialCellPred_def R Y (-F)).mp hpred_neg
      have hW_mem : -F ∈ dissectionPatterns W :=
        hY'.2.1 (-F) hpred_neg'.1 hpred_neg'.2.1 hpred_neg'.2.2
      refine ⟨(neg_mem_dissectionPatterns_iff W F).mp hW_mem, fun hFV ↦ ?_⟩
      exact notMem_dissectionPatterns_of_simplicialCellPred hr_lt hmut hY hpred_neg
        ((neg_mem_dissectionPatterns_iff V F).mpr hFV)

/-- Full characterization of the symmetric difference $\mathcal{F}(W) \triangle \mathcal{F}(V)$
across a single mutation `IsSingleMutation V W R hR` (`1 ≤ r ≤ n`) with any mutation cell `Y`:
`F ∈ ℱ(W) \ ℱ(V)` iff `r < n` and `F` belongs to `τ` or `-τ`; `F ∈ ℱ(V) \ ℱ(W)` iff `r < n` and
`F` belongs to `σ` or `-σ`. -/
theorem isMutationCell_mem_diff_iff {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V W R hR) {Y : Fin n → SignType} (hY : IsMutationCell V W R Y)
    (F : Fin n → SignType) :
    (F ∈ dissectionPatterns W ∧ F ∉ dissectionPatterns V ↔
      r < n ∧ (simplicialCellPred R Y F ∨ simplicialCellPred R (-Y) F)) ∧
    (F ∈ dissectionPatterns V ∧ F ∉ dissectionPatterns W ↔
      r < n ∧ (simplicialCellPred R (flipOn R Y) F ∨ simplicialCellPred R (-flipOn R Y) F)) :=
  ⟨isMutationCell_mem_diff_iff_left hr hrn hmut hY F,
    isMutationCell_mem_diff_iff_left hr hrn hmut.symm hY.symm_flip F⟩

end SymmetricDifference

/-! ### 2. Mutation Types and Pointed Bounds (`1 ≤ j < r`) -/

section MutationTypes

/-- A pair `V → W` is a **mutation of type `(j, k)`** if there exist an `r`-subset `R` witnessing
`IsSingleMutation V W R hR` and a mutation cell `Y` for `V → W` on `R` having `j` negative entries
in `R` and `k` negative entries outside `R`. -/
def IsMutationOfType {n r : ℕ} (V W : Fin n → Fin r → ℝ) (j k : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (hR : R.card = r) (Y : Fin n → SignType),
    IsSingleMutation V W R hR ∧ IsMutationCell V W R Y ∧
      j = (R.filter fun i ↦ Y i = -1).card ∧ k = (Rᶜ.filter fun i ↦ Y i = -1).card

lemma isMutationOfType_def {n r : ℕ} (V W : Fin n → Fin r → ℝ) (j k : ℕ) :
    IsMutationOfType V W j k ↔
      ∃ (R : Finset (Fin n)) (hR : R.card = r) (Y : Fin n → SignType),
        IsSingleMutation V W R hR ∧ IsMutationCell V W R Y ∧
          j = (R.filter fun i ↦ Y i = -1).card ∧
          k = (Rᶜ.filter fun i ↦ Y i = -1).card := by rfl

/-- Bounds `j ≤ r` and `k ≤ n - r` on the type `(j, k)` of a mutation. -/
theorem IsMutationOfType.bounds {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (h : IsMutationOfType V W j k) : j ≤ r ∧ k ≤ n - r := by
  obtain ⟨R, hR, Y, _, _, hj, hk⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hj, ← hR]; exact Finset.card_filter_le _ _
  · rw [hk]
    have hle := Finset.card_filter_le Rᶜ (fun i ↦ Y i = -1)
    rwa [Finset.card_compl, Fintype.card_fin, hR] at hle

lemma card_filter_neg_add_card_filter_neg_self {n : ℕ} (S : Finset (Fin n))
    {Y : Fin n → SignType} (hY : ∀ i, Y i ≠ 0) :
    (S.filter fun i ↦ (-Y) i = -1).card + (S.filter fun i ↦ Y i = -1).card = S.card := by
  have hdisj : Disjoint (S.filter fun i ↦ (-Y) i = -1) (S.filter fun i ↦ Y i = -1) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [Pi.neg_apply, h2] at h1
    revert h1; decide
  have hu : (S.filter fun i ↦ (-Y) i = -1) ∪ (S.filter fun i ↦ Y i = -1) = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Pi.neg_apply]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      have hne := hY i
      cases hYi : Y i with
      | zero => exact (hne hYi).elim
      | pos => left; exact ⟨hi, by decide⟩
      | neg => right; exact ⟨hi, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hu]

/-- Equivalence of mutation types `(j, k) ≡ (r - j, n - r - k)` via antipodal cell `-Y`. -/
theorem IsMutationOfType.flip_cell {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (h : IsMutationOfType V W j k) : IsMutationOfType V W (r - j) (n - r - k) := by
  obtain ⟨R, hR, Y, hsm, hY, hj, hk⟩ := h
  refine ⟨R, hR, -Y, hsm, hY.neg, ?_, ?_⟩
  · have hsum := card_filter_neg_add_card_filter_neg_self R ((isMutationCell_def _ _ _ _).mp hY).1
    omega
  · have hsum := card_filter_neg_add_card_filter_neg_self Rᶜ ((isMutationCell_def _ _ _ _).mp hY).1
    have hRc : Rᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hR]
    omega

/-- Reversal of a type-`(j, k)` mutation `V → W` is a type-`(r - j, k)` mutation `W → V`. -/
theorem IsMutationOfType.symm {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (h : IsMutationOfType V W j k) : IsMutationOfType W V (r - j) k := by
  obtain ⟨R, hR, Y, hsm, hY, hj, hk⟩ := h
  refine ⟨R, hR, flipOn R Y, hsm.symm, hY.symm_flip, ?_, ?_⟩
  · have hsum := card_filter_neg_add_card_filter_neg_self R ((isMutationCell_def _ _ _ _).mp hY).1
    have hflt : (R.filter fun i ↦ flipOn R Y i = -1) = R.filter fun i ↦ (-Y) i = -1 := by
      ext i; simp only [Finset.mem_filter, flipOn_apply, and_congr_right_iff]
      intro hi; simp [hi]
    rw [hflt]; omega
  · have hflt : (Rᶜ.filter fun i ↦ flipOn R Y i = -1) = Rᶜ.filter fun i ↦ Y i = -1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_compl, flipOn_apply, and_congr_right_iff]
      intro hi; simp [hi]
    rw [hflt, hk]

private lemma one_le_j_of_isPointed {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r < n) (hVp : IsPointed V) (hWp : IsPointed W)
    (h : IsMutationOfType V W j k) : 1 ≤ j := by
  obtain ⟨R, hR, Y, hmut, hY, hj, _⟩ := h
  have hmut' := (isSingleMutation_def V W R hR).mp hmut
  have hY' := (isMutationCell_def V W R Y).mp hY
  by_contra hj0
  have hjz : j = 0 := by omega
  have hY_pos_R : ∀ i ∈ R, Y i = 1 := fun i hi ↦ by
    have hem : (R.filter fun m ↦ Y m = -1) = ∅ :=
      Finset.card_eq_zero.mp (hj.symm.trans hjz)
    have hne : Y i ≠ -1 := fun heq ↦ by
      have hm : i ∈ R.filter fun m ↦ Y m = -1 := Finset.mem_filter.mpr ⟨hi, heq⟩
      rw [hem] at hm; exact Finset.notMem_empty i hm
    have hnz := hY'.1 i
    cases hYi : Y i with
    | zero => exact (hnz hYi).elim
    | pos => rfl
    | neg => exact (hne hYi).elim
  have hRc_pos : Rᶜ.Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin, hR]; omega)
  obtain ⟨k₀, hk₀c⟩ := hRc_pos
  have hk₀ : k₀ ∉ R := Finset.mem_compl.mp hk₀c
  let a₀ : Fin r := ⟨0, hr⟩
  have hY_k₀ : Y k₀ ≠ 0 := hY'.1 k₀
  cases hYk : Y k₀ with
  | zero => exact (hY_k₀ hYk).elim
  | pos =>
    obtain ⟨uV, huV⟩ := (isPointed_def V).mp hVp
    have hVk := sum_cramerCoeff_smul hmut'.1 hR k₀
    have hdot : uV ⬝ᵥ V k₀ =
        ∑ a : Fin r, cramerCoeff V R hR a k₀ * (uV ⬝ᵥ V (R.orderEmbOfFin hR a)) := by
      conv_lhs => rw [← hVk]
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    have hneg_sum : uV ⬝ᵥ V k₀ < 0 := by
      rw [hdot]
      have hneg_term : ∀ a : Fin r,
          cramerCoeff V R hR a k₀ * (uV ⬝ᵥ V (R.orderEmbOfFin hR a)) < 0 := fun a ↦ by
        have hcr := (sign_cramerCoeff_of_isMutationCell hmut hY a hk₀).2
        rw [hY_pos_R _ (Finset.orderEmbOfFin_mem R hR a), hYk] at hcr
        have hcr_neg : cramerCoeff V R hR a k₀ < 0 := sign_eq_neg_one_iff.mp (by simpa using hcr)
        exact mul_neg_of_neg_of_pos hcr_neg (huV _)
      have hpos_neg : 0 < ∑ a : Fin r,
          -(cramerCoeff V R hR a k₀ * (uV ⬝ᵥ V (R.orderEmbOfFin hR a))) :=
        Finset.sum_pos' (fun a _ ↦ by linarith [hneg_term a])
          ⟨a₀, Finset.mem_univ a₀, by linarith [hneg_term a₀]⟩
      rw [Finset.sum_neg_distrib] at hpos_neg; linarith
    linarith [huV k₀]
  | neg =>
    obtain ⟨uW, huW⟩ := (isPointed_def W).mp hWp
    have hWk := sum_cramerCoeff_smul hmut'.2.1 hR k₀
    have hdot : uW ⬝ᵥ W k₀ =
        ∑ a : Fin r, cramerCoeff W R hR a k₀ * (uW ⬝ᵥ W (R.orderEmbOfFin hR a)) := by
      conv_lhs => rw [← hWk]
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    have hneg_sum : uW ⬝ᵥ W k₀ < 0 := by
      rw [hdot]
      have hneg_term : ∀ a : Fin r,
          cramerCoeff W R hR a k₀ * (uW ⬝ᵥ W (R.orderEmbOfFin hR a)) < 0 := fun a ↦ by
        have hcr := (sign_cramerCoeff_of_isMutationCell hmut hY a hk₀).1
        rw [hY_pos_R _ (Finset.orderEmbOfFin_mem R hR a), hYk] at hcr
        have hcr_neg : cramerCoeff W R hR a k₀ < 0 := sign_eq_neg_one_iff.mp (by simpa using hcr)
        exact mul_neg_of_neg_of_pos hcr_neg (huW _)
      have hpos_neg : 0 < ∑ a : Fin r,
          -(cramerCoeff W R hR a k₀ * (uW ⬝ᵥ W (R.orderEmbOfFin hR a))) :=
        Finset.sum_pos' (fun a _ ↦ by linarith [hneg_term a])
          ⟨a₀, Finset.mem_univ a₀, by linarith [hneg_term a₀]⟩
      rw [Finset.sum_neg_distrib] at hpos_neg; linarith
    linarith [huW k₀]

/-- For pointed configurations `V, W` in general position (`1 ≤ r < n`), no mutation of type
`(0, k)` or `(r, k)` can occur: every mutation has `1 ≤ j` and `j < r`. -/
theorem IsMutationOfType.j_ne_zero_of_isPointed {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r < n) (hVp : IsPointed V) (hWp : IsPointed W)
    (h : IsMutationOfType V W j k) : 1 ≤ j ∧ j < r := by
  have hj1 := one_le_j_of_isPointed hr hrn hVp hWp h
  have hj2 := one_le_j_of_isPointed hr hrn hWp hVp h.symm
  have hle := h.bounds.1
  omega

end MutationTypes

/-! ### 3. Simplicial Cell Faces, Cell Polynomials, and `lem:mutation` -/

section SimplicialCellPolynomials

/-- Finite set of all faces `F : Fin n → SignType` in the simplicial mutation cell `(R, Y)`. -/
noncomputable def simplicialCellFaces {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    Finset (Fin n → SignType) := by
  classical
  exact Finset.univ.filter fun F ↦ simplicialCellPred R Y F

lemma simplicialCellFaces_def {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    simplicialCellFaces R Y = by
      classical exact Finset.univ.filter fun F ↦ simplicialCellPred R Y F := by
  rfl

@[simp]
lemma mem_simplicialCellFaces_iff {n : ℕ} (R : Finset (Fin n)) (Y F : Fin n → SignType) :
    F ∈ simplicialCellFaces R Y ↔ simplicialCellPred R Y F := by
  classical
  simp [simplicialCellFaces]

/-- Bivariate face polynomial `∑_{F ∈ τ} x^{|F_0|} y^{|F_-|}` of a simplicial mutation cell `(R, Y)`
in `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def simplicialCellPoly {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ F ∈ simplicialCellFaces R Y, MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F

lemma simplicialCellPoly_def {n : ℕ} (R : Finset (Fin n)) (Y : Fin n → SignType) :
    simplicialCellPoly R Y =
      ∑ F ∈ simplicialCellFaces R Y,
        MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F := by rfl

/-- Closed form for `simplicialCellPoly R Y`: if `Y` is nowhere zero, `R.card = r`, `Y` has `j`
negative entries on `R` and `k` negative entries outside `R`, then
`simplicialCellPoly R Y = y^k * ((x + 1)^(r - j) * (x + y)^j - x^r)`. -/
theorem simplicialCellPoly_eq {n r j k : ℕ} {R : Finset (Fin n)} (hR : R.card = r)
    {Y : Fin n → SignType} (hY : ∀ i : Fin n, Y i ≠ 0)
    (hj : j = (R.filter fun i ↦ Y i = -1).card)
    (hk : k = (Rᶜ.filter fun i ↦ Y i = -1).card) :
    simplicialCellPoly R Y =
      MvPolynomial.X 1 ^ k *
        ((MvPolynomial.X 0 + 1) ^ (r - j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j -
          MvPolynomial.X 0 ^ r) := by
  classical
  let φ : (Fin n → SignType) → MvPolynomial (Fin 2) ℤ :=
    fun F ↦ MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F
  let S : Finset (Fin n → SignType) := Finset.univ.filter fun F ↦
    (∀ i ∈ R, F i = Y i ∨ F i = 0) ∧ (∀ i ∉ R, F i = Y i)
  let F₀ : Fin n → SignType := fun i ↦ if i ∈ R then 0 else Y i
  have hF₀_mem : F₀ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ F₀, fun i hi ↦ Or.inr (by simp [F₀, hi]), fun i hi ↦ by simp [F₀, hi]⟩
  have hcell_eq : simplicialCellFaces R Y = S.erase F₀ := by
    ext F
    simp only [mem_simplicialCellFaces_iff, simplicialCellPred_def, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨h1, ⟨i, hi, hne⟩, h2⟩
      refine ⟨fun heq ↦ hne ?_, h1, h2⟩
      rw [heq]; simp [F₀, hi]
    · rintro ⟨hne, h1, h2⟩
      refine ⟨h1, ?_, h2⟩
      by_contra hall
      push Not at hall
      apply hne
      ext i
      by_cases hi : i ∈ R
      · simp [F₀, hi, hall i hi]
      · simp [F₀, hi, h2 i hi]
  have hzero_F₀ : zeroCount F₀ = r := by
    rw [zeroCount_def]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ F₀ i = 0) = R := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F₀]
      by_cases hi : i ∈ R <;> simp [hi, hY i]
    rw [hflt, hR]
  have hneg_F₀ : negCount F₀ = k := by
    rw [negCount_def, hk]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, F₀]
    by_cases hi : i ∈ R
    · have h0 : ((0 : SignType) = -1) ↔ False := by decide
      simp [hi, h0]
    · simp [hi]
  have hadd_F₀ : simplicialCellPoly R Y + MvPolynomial.X 1 ^ k * MvPolynomial.X 0 ^ r =
      ∑ F ∈ S, φ F := by
    rw [simplicialCellPoly_def, hcell_eq]
    have hF₀_val : φ F₀ = MvPolynomial.X 1 ^ k * MvPolynomial.X 0 ^ r := by
      simp [φ, hzero_F₀, hneg_F₀, mul_comm]
    rw [← hF₀_val]
    exact Finset.sum_erase_add S φ hF₀_mem
  let mapA : Finset (Fin n) → (Fin n → SignType) :=
    fun A i ↦ if i ∈ R then (if i ∈ A then Y i else 0) else Y i
  have hS_bij : ∑ F ∈ S, φ F = ∑ A ∈ R.powerset, φ (mapA A) := by
    symm
    refine Finset.sum_bij (fun A _ ↦ mapA A) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
      (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_, fun i hi ↦ by simp [mapA, hi]⟩
      by_cases hiA : i ∈ A <;> simp [mapA, hi, hiA]
    · ext i
      have h1 := Finset.mem_powerset.mp hA₁
      have h2 := Finset.mem_powerset.mp hA₂
      constructor <;> intro hi
      · have hiR : i ∈ R := h1 hi
        have hval := congrFun heq i
        simp only [mapA, hiR, ↓reduceIte, hi] at hval
        by_contra hni
        simp only [hni, ↓reduceIte] at hval
        exact hY i hval
      · have hiR : i ∈ R := h2 hi
        have hval := congrFun heq i
        simp only [mapA, hiR, ↓reduceIte, hi] at hval
        by_contra hni
        simp only [hni, ↓reduceIte] at hval
        exact hY i hval.symm
    · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hF).2
      refine ⟨R.filter (fun i ↦ F i = Y i), Finset.mem_powerset.mpr (Finset.filter_subset _ R), ?_⟩
      ext i
      by_cases hi : i ∈ R
      · rcases h1 i hi with hFY | hF0
        · simp [mapA, hi, hFY]
        · have hne : ¬ (0 : SignType) = Y i := fun h ↦ hY i h.symm
          simp [mapA, hi, hF0, hne]
      · simp [mapA, hi, h2 i hi]
  let f : Fin n → MvPolynomial (Fin 2) ℤ := fun i ↦ if Y i = -1 then MvPolynomial.X 1 else 1
  let g : Fin n → MvPolynomial (Fin 2) ℤ := fun _ ↦ MvPolynomial.X 0
  have hterm_eq : ∀ A ∈ R.powerset,
      φ (mapA A) = MvPolynomial.X 1 ^ k * ((∏ i ∈ A, f i) * (∏ i ∈ R \ A, g i)) := by
    intro A hA
    have hAR : A ⊆ R := Finset.mem_powerset.mp hA
    have hzeroA : zeroCount (mapA A) = (R \ A).card := by
      rw [zeroCount_def]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mapA]
      by_cases hiR : i ∈ R
      · by_cases hiA : i ∈ A <;> simp [hiR, hiA, hY i]
      · simp [hiR, hY i]
    have hnegA : negCount (mapA A) = (A.filter fun i ↦ Y i = -1).card + k := by
      rw [negCount_def, hk]
      have hpart : (Finset.univ.filter fun i : Fin n ↦ mapA A i = -1) =
          (A.filter fun i ↦ Y i = -1) ∪ (Rᶜ.filter fun i ↦ Y i = -1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_compl, mapA]
        by_cases hiR : i ∈ R
        · by_cases hiA : i ∈ A
          · simp [hiR, hiA]
          · have h0 : ((0 : SignType) = -1) ↔ False := by decide
            simp [hiR, hiA, h0]
        · have hiA : i ∉ A := fun h ↦ hiR (hAR h)
          simp [hiR, hiA]
      rw [hpart, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hi2).1)
        (hAR (Finset.mem_filter.mp hi1).1)
    have hprod_f : ∏ i ∈ A, f i = MvPolynomial.X 1 ^ (A.filter fun i ↦ Y i = -1).card := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not A (fun i ↦ Y i = -1) f
      have h1 : ∏ i ∈ A.filter (fun i ↦ Y i = -1), f i =
          MvPolynomial.X 1 ^ (A.filter fun i ↦ Y i = -1).card := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ MvPolynomial.X 1)
            fun i hi ↦ by simp [f, (Finset.mem_filter.mp hi).2],
          Finset.prod_const]
      have h2 : ∏ i ∈ A.filter (fun i ↦ ¬ Y i = -1), f i = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [f, (Finset.mem_filter.mp hi).2]
      rw [← hsplit, h1, h2, mul_one]
    have hprod_g : ∏ i ∈ R \ A, g i = MvPolynomial.X 0 ^ (R \ A).card := by
      simp [g]
    dsimp only [φ]
    rw [hzeroA, hnegA, hprod_f, hprod_g, pow_add]
    ring
  have hpow_sum : ∑ A ∈ R.powerset, (∏ i ∈ A, f i) * (∏ i ∈ R \ A, g i) =
      ∏ i ∈ R, (f i + g i) := (Finset.prod_add f g R).symm
  have hprod_R : ∏ i ∈ R, (f i + g i) =
      (MvPolynomial.X 0 + 1) ^ (r - j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not R (fun i ↦ Y i = -1) (fun i ↦ f i + g i)
    have h1 : ∏ i ∈ R.filter (fun i ↦ Y i = -1), (f i + g i) =
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ MvPolynomial.X 0 + MvPolynomial.X 1)
          fun i hi ↦ by simp [f, g, (Finset.mem_filter.mp hi).2, add_comm],
        Finset.prod_const, ← hj]
    have h2 : ∏ i ∈ R.filter (fun i ↦ ¬ Y i = -1), (f i + g i) =
        (MvPolynomial.X 0 + 1) ^ (r - j) := by
      have hcard : (R.filter fun i ↦ ¬ Y i = -1).card = r - j := by
        have htot := Finset.card_filter_add_card_filter_not (s := R) (fun i ↦ Y i = -1)
        rw [hR, ← hj] at htot; omega
      rw [Finset.prod_congr rfl (g := fun _ ↦ MvPolynomial.X 0 + 1)
          fun i hi ↦ by simp [f, g, (Finset.mem_filter.mp hi).2, add_comm],
        Finset.prod_const, hcard]
    rw [← hsplit, h1, h2, mul_comm]
  have hS_eq : ∑ F ∈ S, φ F =
      MvPolynomial.X 1 ^ k *
        ((MvPolynomial.X 0 + 1) ^ (r - j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j) := by
    rw [hS_bij, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hpow_sum, hprod_R]
  rw [hS_eq] at hadd_F₀
  calc simplicialCellPoly R Y
      = (simplicialCellPoly R Y + MvPolynomial.X 1 ^ k * MvPolynomial.X 0 ^ r) -
          MvPolynomial.X 1 ^ k * MvPolynomial.X 0 ^ r := by ring
    _ = MvPolynomial.X 1 ^ k *
          ((MvPolynomial.X 0 + 1) ^ (r - j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j -
            MvPolynomial.X 0 ^ r) := by rw [hadd_F₀]; ring

/-- Disjointness of antipodal simplicial mutation cell face finsets `simplicialCellFaces R Y` and
`simplicialCellFaces R (-Y)` when `Y` is nowhere zero. -/
theorem disjoint_simplicialCellFaces_neg {n : ℕ} (R : Finset (Fin n)) {Y : Fin n → SignType}
    (hY : ∀ i : Fin n, Y i ≠ 0) :
    Disjoint (simplicialCellFaces R Y) (simplicialCellFaces R (-Y)) := by
  rw [Finset.disjoint_left]
  intro F hFY hFnegY
  rw [mem_simplicialCellFaces_iff, simplicialCellPred_def] at hFY hFnegY
  obtain ⟨i, hiR, hi_ne⟩ := hFY.2.1
  have hi1 : F i = Y i := (hFY.1 i hiR).resolve_right hi_ne
  have hi2 : F i = -Y i := (hFnegY.1 i hiR).resolve_right hi_ne
  exact hY i (SignType.self_eq_neg_iff.mp (hi1.symm.trans hi2))

lemma sum_sub_sum_eq_sdiff {α M : Type*} [DecidableEq α] [AddCommGroup M]
    (A B : Finset α) (φ : α → M) :
    (∑ x ∈ A, φ x) - (∑ x ∈ B, φ x) = (∑ x ∈ A \ B, φ x) - (∑ x ∈ B \ A, φ x) := by
  have hA : ∑ x ∈ A, φ x = (∑ x ∈ A \ B, φ x) + ∑ x ∈ A ∩ B, φ x := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2), Finset.sdiff_union_inter]
  have hB : ∑ x ∈ B, φ x = (∑ x ∈ B \ A, φ x) + ∑ x ∈ A ∩ B, φ x := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2), Finset.sdiff_union_inter]
  rw [hA, hB]; abel

/-- Mutation $f$-polynomial difference (`lem:mutation`, `eq:f-g-mutation`): if `1 ≤ r ≤ n` and
`V → W` is a mutation of type `(j, k)`, then
`f_W(x, y) - f_V(x, y) =`
`(y^k - y^(n - r - k)) * ((x + 1)^(r - j) * (x + y)^j - (x + 1)^j * (x + y)^(r - j))`. -/
theorem fPoly_sub_of_isMutationOfType {n r j k : ℕ} {V W : Fin n → Fin r → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hmut : IsMutationOfType V W j k) :
    fPoly W - fPoly V =
      (MvPolynomial.X 1 ^ k - MvPolynomial.X 1 ^ (n - r - k)) *
        ((MvPolynomial.X 0 + 1) ^ (r - j) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ j -
         (MvPolynomial.X 0 + 1) ^ j * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (r - j)) := by
  classical
  have hbounds := hmut.bounds
  rcases eq_or_lt_of_le hrn with rfl | hr_lt
  · obtain ⟨_, _, _, hsm, _, _, _⟩ := hmut
    have hsm' := (isSingleMutation_def _ _ _ _).mp hsm
    have hdis : dissectionFinset W = dissectionFinset V := by
      ext F
      simp only [mem_dissectionFinset_iff, mem_dissectionPatterns_of_card_eq hsm'.2.1,
        mem_dissectionPatterns_of_card_eq hsm'.1]
    have hk0 : k = 0 := by omega
    rw [fPoly_def, fPoly_def, hdis, sub_self, hk0]
    simp
  · obtain ⟨R, hR, Y, hsm, hY, hj, hk⟩ := hmut
    have hY' := (isMutationCell_def _ _ _ _).mp hY
    have hYsym' := (isMutationCell_def _ _ _ _).mp hY.symm_flip
    let φ : (Fin n → SignType) → MvPolynomial (Fin 2) ℤ :=
      fun F ↦ MvPolynomial.X 0 ^ zeroCount F * MvPolynomial.X 1 ^ negCount F
    have hW_diff : dissectionFinset W \ dissectionFinset V =
        simplicialCellFaces R Y ∪ simplicialCellFaces R (-Y) := by
      ext F
      simp only [Finset.mem_sdiff, mem_dissectionFinset_iff, Finset.mem_union,
        mem_simplicialCellFaces_iff]
      rw [(isMutationCell_mem_diff_iff hr hrn hsm hY F).1]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr_lt, h⟩⟩
    have hV_diff : dissectionFinset V \ dissectionFinset W =
        simplicialCellFaces R (flipOn R Y) ∪ simplicialCellFaces R (-flipOn R Y) := by
      ext F
      simp only [Finset.mem_sdiff, mem_dissectionFinset_iff, Finset.mem_union,
        mem_simplicialCellFaces_iff]
      rw [(isMutationCell_mem_diff_iff hr hrn hsm hY F).2]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hr_lt, h⟩⟩
    have hsum_W : ∑ F ∈ dissectionFinset W \ dissectionFinset V, φ F =
        simplicialCellPoly R Y + simplicialCellPoly R (-Y) := by
      rw [hW_diff, Finset.sum_union (disjoint_simplicialCellFaces_neg R hY'.1)]
      rfl
    have hsum_V : ∑ F ∈ dissectionFinset V \ dissectionFinset W, φ F =
        simplicialCellPoly R (flipOn R Y) + simplicialCellPoly R (-flipOn R Y) := by
      rw [hV_diff, Finset.sum_union (disjoint_simplicialCellFaces_neg R hYsym'.1)]
      rfl
    have hj_neg : r - j = (R.filter fun i ↦ (-Y) i = -1).card := by
      have := card_filter_neg_add_card_filter_neg_self R hY'.1
      rw [hR, ← hj] at this; omega
    have hk_neg : n - r - k = (Rᶜ.filter fun i ↦ (-Y) i = -1).card := by
      have := card_filter_neg_add_card_filter_neg_self Rᶜ hY'.1
      have hRc : Rᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hR]
      rw [hRc, ← hk] at this; omega
    have hj_flip : r - j = (R.filter fun i ↦ flipOn R Y i = -1).card := by
      rw [hj_neg]; congr 1; ext i
      simp only [Finset.mem_filter, flipOn_apply, and_congr_right_iff]
      intro hi; simp [hi]
    have hk_flip : k = (Rᶜ.filter fun i ↦ flipOn R Y i = -1).card := by
      rw [hk]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_compl, flipOn_apply, and_congr_right_iff]
      intro hi; simp [hi]
    have hj_neg_flip : j = (R.filter fun i ↦ (-flipOn R Y) i = -1).card := by
      have := card_filter_neg_add_card_filter_neg_self R hYsym'.1
      rw [hR, ← hj_flip] at this; omega
    have hk_neg_flip : n - r - k = (Rᶜ.filter fun i ↦ (-flipOn R Y) i = -1).card := by
      have := card_filter_neg_add_card_filter_neg_self Rᶜ hYsym'.1
      have hRc : Rᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hR]
      rw [hRc, ← hk_flip] at this; omega
    have hpoly_Y := simplicialCellPoly_eq hR hY'.1 hj hk
    have hpoly_nY := simplicialCellPoly_eq hR
      (fun i h ↦ hY'.1 i (by simpa using congrArg (-·) h)) hj_neg hk_neg
    have hpoly_fY := simplicialCellPoly_eq hR hYsym'.1 hj_flip hk_flip
    have hpoly_nfY := simplicialCellPoly_eq hR
      (fun i h ↦ hYsym'.1 i (by simpa using congrArg (-·) h))
      hj_neg_flip hk_neg_flip
    have hsub1 : r - (r - j) = j := by omega
    rw [hsub1] at hpoly_nY hpoly_fY
    rw [fPoly_def, fPoly_def, sum_sub_sum_eq_sdiff _ _ φ, hsum_W, hsum_V,
      hpoly_Y, hpoly_nY, hpoly_fY, hpoly_nfY]
    ring

end SimplicialCellPolynomials

end Papers.arxiv_2504_07752
end
