module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

/-!
# Cyclic Run Enumeration (`arXiv:2503.12894v1`, Section 2 & Appendix)

This module formalizes the closed-form cyclic zero-run enumerator `threeSymbolRunCount k l L j`
(`D_j(k, l, L_j)`), its divisibility and category decomposition in the Appendix, and the
exact subset enumeration theorem `card_subsets_with_runs` from Anamika Singh, Abhay Kumar Singh,
and Eitan Yaakobi, *"Function-Correcting Codes for $b$-Symbol Read Channels"*
(`arXiv:2503.12894v1`), inside `namespace Papers.«arxiv-2503.12894»`.

## Main declarations

* `threeSymbolRunCount`: closed-form enumerator `D_j(k, l, L)`.
* `appendix_threeSymbolRunCount_eq_categories`: divisibility by `L` and identity equating
  `D_j(k, l, L)` to `2 * Cat1 + Cat2 + Cat3` (with the corrected Category 3 binomial factor).
* `indVec`: indicator vector `Fin k → Bool` of a subset `S : Finset (Fin k)`.
* `runSubsets`: finset of size-`l` subsets of `Fin k` having `L` maximal cyclic runs of
  complement elements with `j` runs of size `1`.
* `card_subsets_with_runs`: proof that `(runSubsets k l L j).card = threeSymbolRunCount k l L j`
  for `1 ≤ L ≤ l`, `j < L`, and `l + L < k`.
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

section CyclicRuns

/-- Closed-form enumerator `D_j(k, l, L)` from Section 2 and the Appendix:
`(k * choose (l - 1) (L - 1) * choose (k - l - L - 1) (L - j - 1) * choose L j) / L`
when `1 ≤ L`, `j < L`, and `l + L < k`, and `0` otherwise (matching the standard integer
binomial convention where negative upper or lower indices give `0`). -/
def threeSymbolRunCount (k l L j : ℕ) : ℕ :=
  if L = 0 ∨ L ≤ j ∨ k ≤ l + L then 0 else
    (k * Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
      Nat.choose L j) / L

/-- Definitional expansion of `threeSymbolRunCount`. -/
theorem threeSymbolRunCount_def (k l L j : ℕ) :
    threeSymbolRunCount k l L j =
      if L = 0 ∨ L ≤ j ∨ k ≤ l + L then 0 else
        (k * Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
          Nat.choose L j) / L := by
  simp [threeSymbolRunCount]

/-- **Appendix Divisibility & Category Sum Identity**: For `1 ≤ L ≤ l`, `j < L`, and `l + L < k`,
`L` divides `k * choose (l - 1) (L - 1) * choose (k - l - L - 1) (L - j - 1) * choose L j`, and
`threeSymbolRunCount k l L j` equals `2 * Cat1 + Cat2 + Cat3`, with the corrected Category 3
factor `choose (k - l - L) (L - j) * choose (L - 1) j * choose (l - 1) (L - 1)`. -/
theorem appendix_threeSymbolRunCount_eq_categories {k l L j : ℕ}
    (hL : 1 ≤ L) (hLl : L ≤ l) (hjL : j < L) (hkl : l + L < k) :
    L ∣ k * Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
        Nat.choose L j ∧
      threeSymbolRunCount k l L j =
        2 * (Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j *
            Nat.choose (l - 1) (L - 1)) +
          Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j * Nat.choose (l - 1) L +
          Nat.choose (k - l - L) (L - j) * Nat.choose (L - 1) j * Nat.choose (l - 1) (L - 1) := by
  have h1 : l * Nat.choose (l - 1) (L - 1) = L * Nat.choose l L := by
    have hm := Nat.add_one_mul_choose_eq (l - 1) (L - 1)
    rwa [Nat.sub_add_cancel (hL.trans hLl), Nat.sub_add_cancel hL, mul_comm _ L] at hm
  have h2 : Nat.choose L j * (L - j) = L * Nat.choose (L - 1) j := by
    have hm := Nat.choose_mul_succ_eq (L - 1) j
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
    rw [hL1, mul_comm (Nat.choose (L - 1) j) L] at hm
    exact hm.symm
  have h3_aux : (L - j) * Nat.choose (k - l - L) (L - j) =
      (k - l - L) * Nat.choose (k - l - L - 1) (L - j - 1) := by
    have hm := Nat.add_one_mul_choose_eq (k - l - L - 1) (L - j - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k - l - L),
      Nat.sub_add_cancel (by omega : 1 ≤ L - j), mul_comm _ (L - j)] at hm
    exact hm.symm
  have hk_split : k = l + (k - l - L) + L := by omega
  have hmul : k * Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
      Nat.choose L j =
      L * (Nat.choose l L * Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j +
        Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L) (L - j) * Nat.choose (L - 1) j +
        Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
          Nat.choose L j) := by
    calc k * Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j
        = (l + (k - l - L) + L) * Nat.choose (l - 1) (L - 1) *
            Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j := by
          conv_lhs => arg 1; arg 1; arg 1; rw [hk_split]
      _ = (l * Nat.choose (l - 1) (L - 1)) * Nat.choose (k - l - L - 1) (L - j - 1) *
            Nat.choose L j +
          Nat.choose (l - 1) (L - 1) * ((k - l - L) * Nat.choose (k - l - L - 1) (L - j - 1)) *
            Nat.choose L j +
          L * (Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
            Nat.choose L j) := by ring
      _ = (L * Nat.choose l L) * Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j +
          Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L) (L - j) *
            (Nat.choose L j * (L - j)) +
          L * (Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
            Nat.choose L j) := by
          rw [h1, ← h3_aux]; ring
      _ = L * (Nat.choose l L * Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j +
            Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L) (L - j) * Nat.choose (L - 1) j +
            Nat.choose (l - 1) (L - 1) * Nat.choose (k - l - L - 1) (L - j - 1) *
              Nat.choose L j) := by
          rw [h2]; ring
  refine ⟨⟨_, hmul⟩, ?_⟩
  have hcond : ¬ (L = 0 ∨ L ≤ j ∨ k ≤ l + L) := by omega
  rw [threeSymbolRunCount, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), hmul,
    Nat.mul_div_cancel_left _ hL]
  have hpascal : Nat.choose l L = Nat.choose (l - 1) (L - 1) + Nat.choose (l - 1) L := by
    have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel (hL.trans hLl)
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL
    conv_lhs => rw [← hl1, ← hL1]
    rw [Nat.choose_succ_succ', hL1, add_comm]
  rw [hpascal]
  ring

/-- **Appendix Category 3 Discrepancy Verification**: At `(k, l, L, j) = (7, 2, 2, 1)` (where
`1 ≤ L ≤ l`, `j < L`, and `l + L < k`), the true value `threeSymbolRunCount 7 2 2 1` is `7`
(matching `2 * Cat1 + Cat2 + Cat3_corrected = 2 * 2 + 0 + 3 = 7`), whereas the Category 3
expression printed in the Appendix of `arXiv:2503.12894v1`,
`choose (k - l - L - 1) (L - j) * choose L j * choose (l - 1) (L - 1)`, evaluates to
`choose 2 1 * choose 2 1 * choose 1 1 = 4`, giving a total of `2 * 2 + 0 + 4 = 8 ≠ 7`. -/
theorem appendix_category3_discrepancy :
    threeSymbolRunCount 7 2 2 1 = 7 ∧
      2 * (Nat.choose (7 - 2 - 2 - 1) (2 - 1 - 1) * Nat.choose 2 1 * Nat.choose (2 - 1) (2 - 1)) +
        Nat.choose (7 - 2 - 2 - 1) (2 - 1 - 1) * Nat.choose 2 1 * Nat.choose (2 - 1) 2 +
        Nat.choose (7 - 2 - 2 - 1) (2 - 1) * Nat.choose 2 1 * Nat.choose (2 - 1) (2 - 1) = 8 := by
  decide

private def posComps (n m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter fun c ↦ ∑ r : Fin m, c r = n

private lemma card_posComps (n m : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (posComps n m).card = Nat.choose (n - 1) (m - 1) := by
  classical
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Nat.sub_self, Nat.choose_zero_right]
      have hsing : posComps n 1 = {fun _ ↦ n} := by
        ext c
        simp only [posComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩
          ext i
          obtain rfl : i = 0 := Subsingleton.elim i 0
          simpa using hsum
        · rintro rfl
          exact ⟨fun _ ↦ ⟨hn, le_rfl⟩, by simp⟩
      rw [hsing, Finset.card_singleton]
    | succ m =>
      have hbij : (posComps n (m + 2)).card =
          ∑ a ∈ Finset.Ico 1 n, (posComps (n - a) (m + 1)).card := by
        have hpart : posComps n (m + 2) =
            (Finset.Ico 1 n).biUnion fun a ↦
              (posComps (n - a) (m + 1)).image fun c ↦ Fin.cons a c := by
          ext f
          simp only [posComps, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
            Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          constructor
          · rintro ⟨hf, hsum⟩
            have hsum_split : f 0 + ∑ i : Fin (m + 1), f i.succ = n := by
              rwa [← Fin.sum_univ_succ]
            have hf0 := hf 0
            have hf_tail_pos : 1 ≤ ∑ i : Fin (m + 1), f i.succ := by
              calc 1 ≤ f (0 : Fin (m + 1)).succ := (hf (0 : Fin (m + 1)).succ).1
                _ ≤ ∑ i : Fin (m + 1), f i.succ :=
                  Finset.single_le_sum (fun i _ ↦ Nat.zero_le (f i.succ))
                    (Finset.mem_univ (0 : Fin (m + 1)))
            have hf_tail_eq : ∑ i : Fin (m + 1), f i.succ = n - f 0 := by omega
            refine ⟨f 0, ⟨hf0.1, by omega⟩, fun i ↦ f i.succ, ⟨fun i ↦ ?_, hf_tail_eq⟩, ?_⟩
            · have hi := hf i.succ
              have hle : f i.succ ≤ ∑ j : Fin (m + 1), f j.succ :=
                Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f j.succ)) (Finset.mem_univ i)
              exact ⟨hi.1, hle.trans hf_tail_eq.le⟩
            · ext i; cases i using Fin.cases <;> simp
          · rintro ⟨a, ⟨ha1, han⟩, c, ⟨hc, hcsum⟩, rfl⟩
            refine ⟨fun i ↦ ?_, ?_⟩
            · cases i using Fin.cases with
              | zero => exact ⟨ha1, han.le⟩
              | succ j => exact ⟨(hc j).1, (hc j).2.trans (Nat.sub_le _ _)⟩
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              omega
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ ?_
          intro c₁ c₂ h
          ext i
          exact congrFun h i.succ
        · intro a₁ _ a₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f h1 h2
          rcases Finset.mem_image.mp h1 with ⟨c₁, -, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨c₂, -, heq⟩
          exact hne (by simpa using (congrFun heq 0).symm)
      rw [hbij]
      have ih_sum : ∑ a ∈ Finset.Ico 1 n, (posComps (n - a) (m + 1)).card =
          ∑ a ∈ Finset.Ico 1 n, Nat.choose (n - a - 1) m :=
        Finset.sum_congr rfl fun a ha ↦ ih (n - a) (by omega)
          (by have := (Finset.mem_Ico.mp ha).2; omega)
      rw [ih_sum]
      rw [show ∑ a ∈ Finset.Ico 1 n, Nat.choose (n - a - 1) m =
          ∑ j ∈ Finset.range (n - 1), Nat.choose j m from by
        refine Finset.sum_bij (fun a _ ↦ n - a - 1)
          (fun a ha ↦ Finset.mem_range.mpr (by
            have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp ha).2; omega))
          (fun a₁ ha₁ a₂ ha₂ h ↦ by
            have := (Finset.mem_Ico.mp ha₁).2; have := (Finset.mem_Ico.mp ha₂).2; omega)
          (fun j hj ↦ ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by
            have := Finset.mem_range.mp hj; omega,
            by have := Finset.mem_range.mp hj; omega⟩,
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ ↦ rfl)]
      clear ih ih_sum hbij
      rw [show m + 1 + 1 - 1 = m + 1 from by omega]
      induction n - 1 with
      | zero => simp
      | succ d hd =>
        rw [Finset.sum_range_succ, hd, Nat.choose_succ_succ', add_comm]

private lemma card_unocc_compositions (k l L j : ℕ) (hL : 1 ≤ L) (hjL : j < L) (hkl : l + L < k) :
    ((posComps (k - l) L).filter fun c ↦
      (Finset.univ.filter fun r : Fin L ↦ c r = 1).card = j).card =
      Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j := by
  classical
  let S := (posComps (k - l) L).filter fun c ↦
    (Finset.univ.filter fun r : Fin L ↦ c r = 1).card = j
  let P := (Finset.univ : Finset (Fin L)).powersetCard j
  have hsum : S.card = ∑ J ∈ P,
      ((posComps (k - l) L).filter fun c ↦
        (Finset.univ.filter fun r : Fin L ↦ c r = 1) = J).card := by
    have hpart : S = P.biUnion fun J ↦ (posComps (k - l) L).filter fun c ↦
        (Finset.univ.filter fun r : Fin L ↦ c r = 1) = J := by
      ext c
      simp only [S, P, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun ⟨hc, hcard⟩ ↦ ⟨_, hcard, hc, rfl⟩, fun ⟨J, hJ, hc, heq⟩ ↦ ⟨hc, heq ▸ hJ⟩⟩
    rw [hpart, Finset.card_biUnion]
    intro J₁ _ J₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
  have hfiber (J : Finset (Fin L)) (hJ : J ∈ P) :
      ((posComps (k - l) L).filter fun c ↦
        (Finset.univ.filter fun r : Fin L ↦ c r = 1) = J).card =
        Nat.choose (k - l - L - 1) (L - j - 1) := by
    have hJ_card : J.card = j := (Finset.mem_powersetCard.mp hJ).2
    have hJc_card : Jᶜ.card = L - j := by
      rw [Finset.card_compl, Fintype.card_fin, hJ_card]
    let e : {r : Fin L // r ∈ Jᶜ} ≃ Fin (L - j) := Finset.equivFinOfCardEq hJc_card
    let ψ : (Fin (L - j) → ℕ) → (Fin L → ℕ) := fun d r ↦
      if h : r ∈ J then 1 else 1 + d (e ⟨r, Finset.mem_compl.mpr h⟩)
    have hsum_Jc (f : Fin L → ℕ) :
        ∑ r ∈ Jᶜ, f r = ∑ t : Fin (L - j), f (e.symm t).1 := by
      refine Finset.sum_bij (fun r hr ↦ e ⟨r, hr⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective h))
        (fun t _ ↦ ⟨(e.symm t).1, (e.symm t).2, e.apply_symm_apply t⟩)
        (fun r hr ↦ by rw [e.symm_apply_apply])
    have hkl_pos : 1 ≤ k - l - L := by omega
    have hbij : ((posComps (k - l) L).filter fun c ↦
        (Finset.univ.filter fun r : Fin L ↦ c r = 1) = J).card =
        (posComps (k - l - L) (L - j)).card := by
      symm
      refine Finset.card_bij (fun d _ ↦ ψ d) ?_ ?_ ?_
      · intro d hd
        have hd_mem := (Finset.mem_filter.mp hd).1
        have hd_sum := (Finset.mem_filter.mp hd).2
        have hd_pos : ∀ t : Fin (L - j), 1 ≤ d t := fun t ↦
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd_mem t)).1
        have hsum_ψ : ∑ r : Fin L, ψ d r = k - l := by
          rw [← Finset.sum_add_sum_compl J]
          have hJsum : ∑ r ∈ J, ψ d r = j := by
            calc ∑ r ∈ J, ψ d r = ∑ _r ∈ J, 1 := Finset.sum_congr rfl fun r hr ↦ by simp [ψ, hr]
              _ = j := by rw [Finset.sum_const, smul_eq_mul, mul_one, hJ_card]
          have hJcsum : ∑ r ∈ Jᶜ, ψ d r = (L - j) + (k - l - L) := by
            calc ∑ r ∈ Jᶜ, ψ d r
                = ∑ t : Fin (L - j), ψ d (e.symm t).1 := hsum_Jc (ψ d)
              _ = ∑ t : Fin (L - j), (1 + d t) := Finset.sum_congr rfl fun t _ ↦ by
                  have hnt : (e.symm t).1 ∉ J := Finset.mem_compl.mp (e.symm t).2
                  have hback : e ⟨(e.symm t).1, Finset.mem_compl.mpr hnt⟩ = t :=
                    e.apply_symm_apply t
                  simp [ψ, hnt, hback]
              _ = (∑ _t : Fin (L - j), 1) + ∑ t : Fin (L - j), d t := Finset.sum_add_distrib
              _ = (L - j) + (k - l - L) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
                    hd_sum]
          rw [hJsum, hJcsum]; omega
        have hmem_ψ : ψ d ∈ posComps (k - l) L := by
          refine Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsum_ψ⟩
          · by_cases hr : r ∈ J
            · simp [ψ, hr]
            · simp [ψ, hr]
          · calc ψ d r ≤ ∑ r' : Fin L, ψ d r' :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
              _ = k - l := hsum_ψ
        have hfilt_ψ : (Finset.univ.filter fun r : Fin L ↦ ψ d r = 1) = J := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hr : r ∈ J
          · simp [ψ, hr]
          · have hpos := hd_pos (e ⟨r, Finset.mem_compl.mpr hr⟩)
            simp only [ψ, hr, ↓reduceDIte]
            constructor
            · intro h; omega
            · intro hf; exact False.elim hf
        exact Finset.mem_filter.mpr ⟨hmem_ψ, hfilt_ψ⟩
      · intro d₁ _ d₂ _ h
        ext t
        have h1 := congrFun h (e.symm t).1
        have hmem : (e.symm t).1 ∉ J := Finset.mem_compl.mp (e.symm t).2
        simp only [ψ, hmem, ↓reduceDIte] at h1
        have h2 : e ⟨(e.symm t).1, Finset.mem_compl.mpr hmem⟩ = t := e.apply_symm_apply t
        rw [h2] at h1
        omega
      · intro c hc
        have hc1 := (Finset.mem_filter.mp hc).1
        have hcJ := (Finset.mem_filter.mp hc).2
        have hcsum := (Finset.mem_filter.mp hc1).2
        have hc_ge1 : ∀ r : Fin L, 1 ≤ c r := fun r ↦
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc1).1 r)).1
        have hsum_d : ∑ t : Fin (L - j), (c (e.symm t).1 - 1) = k - l - L := by
          have hJ_sum : ∑ r ∈ J, c r = j := by
            calc ∑ r ∈ J, c r = ∑ _r ∈ J, 1 := Finset.sum_congr rfl fun r hr ↦ by
                  have hr' : r ∈ Finset.univ.filter (fun r : Fin L ↦ c r = 1) := hcJ ▸ hr
                  exact (Finset.mem_filter.mp hr').2
              _ = j := by rw [Finset.sum_const, smul_eq_mul, mul_one, hJ_card]
          have hJc_split : ∑ r ∈ Jᶜ, c r =
              ∑ t : Fin (L - j), (1 + (c (e.symm t).1 - 1)) := by
            rw [hsum_Jc]
            refine Finset.sum_congr rfl fun t _ ↦ by
              have := hc_ge1 (e.symm t).1
              omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at hJc_split
          have htot := Finset.sum_add_sum_compl J c
          rw [hcsum, hJ_sum, hJc_split] at htot
          omega
        let d : Fin (L - j) → ℕ := fun t ↦ c (e.symm t).1 - 1
        refine ⟨d, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦
            Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsum_d⟩, ?_⟩
        · have hnt : (e.symm t).1 ∉ (Finset.univ.filter fun r : Fin L ↦ c r = 1) := by
            rw [hcJ]; exact Finset.mem_compl.mp (e.symm t).2
          have hne1 : c (e.symm t).1 ≠ 1 := by simpa using hnt
          have hge1 := hc_ge1 (e.symm t).1
          exact Nat.le_sub_of_add_le (by omega)
        · have hle : d t ≤ ∑ t' : Fin (L - j), d t' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
          exact hle.trans hsum_d.le
        · ext r
          by_cases hr : r ∈ J
          · have hc_r : c r = 1 := by
              have hr' : r ∈ Finset.univ.filter (fun r : Fin L ↦ c r = 1) := hcJ ▸ hr
              exact (Finset.mem_filter.mp hr').2
            simp [ψ, hr, hc_r]
          · simp only [ψ, hr, ↓reduceDIte, d]
            have hr' : r ∉ Finset.univ.filter (fun r : Fin L ↦ c r = 1) := hcJ ▸ hr
            have hne1 : c r ≠ 1 := by simpa using hr'
            have hge1 := hc_ge1 r
            have hback : (e.symm (e ⟨r, Finset.mem_compl.mpr hr⟩)).1 = r :=
              congrArg Subtype.val
                (e.symm_apply_apply ⟨r, Finset.mem_compl.mpr hr⟩)
            rw [hback]
            omega
    rw [hbij, card_posComps (k - l - L) (L - j) (by omega) hkl_pos]
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    show P.card = Nat.choose L j by simp [P]]
  ring

/-- Indicator vector `Fin k → Bool` of a subset `S : Finset (Fin k)`. -/
def indVec {k : ℕ} (S : Finset (Fin k)) : Fin k → Bool :=
  fun i ↦ decide (i ∈ S)

@[simp, grind =]
theorem indVec_apply {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    indVec S i = decide (i ∈ S) := by
  simp [indVec]

private def shiftFrom {k : ℕ} (r₀ : Fin k) (t : ℕ) : Fin k :=
  ((TauCeti.cyclicShiftPerm k) ^ (t + 1)) r₀

private lemma shiftFrom_val {k : ℕ} [NeZero k] (r₀ : Fin k) (t : ℕ) :
    (shiftFrom r₀ t).1 = (r₀.1 + (t + 1)) % k := by
  simp only [shiftFrom]
  induction t with
  | zero =>
    rw [pow_one, TauCeti.cyclicShiftPerm_apply_val]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      add_assoc]

private lemma shiftFrom_inj_lt {k : ℕ} [NeZero k] (r₀ : Fin k) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < k) (ht₂ : t₂ < k) (h : shiftFrom r₀ t₁ = shiftFrom r₀ t₂) : t₁ = t₂ := by
  have hv := congrArg Fin.val h
  rw [shiftFrom_val, shiftFrom_val] at hv
  have hmod : r₀.1 + (t₁ + 1) ≡ r₀.1 + (t₂ + 1) [MOD k] := hv
  have hcancel : (t₁ + 1) % k = (t₂ + 1) % k := Nat.ModEq.add_left_cancel' r₀.1 hmod
  by_cases h1 : t₁ + 1 = k
  · by_cases h2 : t₂ + 1 = k
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega : t₂ + 1 < k)] at hcancel
      omega
  · by_cases h2 : t₂ + 1 = k
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega : t₁ + 1 < k)] at hcancel
      omega
    · rw [Nat.mod_eq_of_lt (by omega : t₁ + 1 < k),
        Nat.mod_eq_of_lt (by omega : t₂ + 1 < k)] at hcancel
      omega

private lemma cyclicShiftPerm_shiftFrom {k : ℕ} (r₀ : Fin k) (t : ℕ) :
    TauCeti.cyclicShiftPerm k (shiftFrom r₀ t) = shiftFrom r₀ (t + 1) := by
  simp only [shiftFrom, ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma shiftFrom_k_sub_one {k : ℕ} [NeZero k] (r₀ : Fin k) :
    shiftFrom r₀ (k - 1) = r₀ := by
  refine Fin.ext ?_
  rw [shiftFrom_val, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne k)),
    Nat.add_mod_right, Nat.mod_eq_of_lt r₀.2]

private lemma shiftFrom_surj {k : ℕ} [NeZero k] (r₀ q : Fin k) :
    ∃ t : Fin k, shiftFrom r₀ t.1 = q := by
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  let t := (q.1 + k - (r₀.1 + 1)) % k
  refine ⟨⟨t, Nat.mod_lt _ hk⟩, Fin.ext ?_⟩
  rw [shiftFrom_val]
  have h1 : (r₀.1 + (t + 1)) % k = (r₀.1 + 1 + t) % k := by ring_nf
  rw [h1, Nat.add_mod_mod, Nat.add_sub_of_le (by omega : r₀.1 + 1 ≤ q.1 + k),
    Nat.add_mod_right, Nat.mod_eq_of_lt q.2]

private lemma inv_pow_shiftFrom {k : ℕ} (r₀ : Fin k) {t d : ℕ} (hdt : d ≤ t) :
    ((TauCeti.cyclicShiftPerm k)⁻¹ ^ d) (shiftFrom r₀ t) = shiftFrom r₀ (t - d) := by
  have hmul : ((TauCeti.cyclicShiftPerm k) ^ d) * ((TauCeti.cyclicShiftPerm k)⁻¹ ^ d) = 1 := by
    clear hdt
    induction d with
    | zero => simp
    | succ d ih =>
      calc ((TauCeti.cyclicShiftPerm k) ^ (d + 1)) * ((TauCeti.cyclicShiftPerm k)⁻¹ ^ (d + 1))
          = ((TauCeti.cyclicShiftPerm k) ^ d * TauCeti.cyclicShiftPerm k) *
              ((TauCeti.cyclicShiftPerm k)⁻¹ * (TauCeti.cyclicShiftPerm k)⁻¹ ^ d) := by
            rw [pow_succ, pow_succ']
        _ = (TauCeti.cyclicShiftPerm k) ^ d *
              ((TauCeti.cyclicShiftPerm k * (TauCeti.cyclicShiftPerm k)⁻¹) *
                (TauCeti.cyclicShiftPerm k)⁻¹ ^ d) := by simp only [mul_assoc]
        _ = (TauCeti.cyclicShiftPerm k) ^ d * (TauCeti.cyclicShiftPerm k)⁻¹ ^ d := by
            rw [mul_inv_cancel, one_mul]
        _ = 1 := ih
  have hid : ((TauCeti.cyclicShiftPerm k) ^ d) (((TauCeti.cyclicShiftPerm k)⁻¹ ^ d)
      (shiftFrom r₀ t)) = shiftFrom r₀ t :=
    (Equiv.Perm.congr_fun hmul (shiftFrom r₀ t)).trans (by simp)
  have hrhs : ((TauCeti.cyclicShiftPerm k) ^ d) (shiftFrom r₀ (t - d)) = shiftFrom r₀ t := by
    simp only [shiftFrom, ← Equiv.Perm.mul_apply, ← pow_add]
    congr 2
    omega
  exact (((TauCeti.cyclicShiftPerm k) ^ d) : Equiv.Perm (Fin k)).injective (hid.trans hrhs.symm)

private def runPref {L : ℕ} (a c : Fin L → ℕ) (m : ℕ) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin L ↦ u.1 < m), (a u + c u)

private lemma runPref_zero {L : ℕ} (a c : Fin L → ℕ) : runPref a c 0 = 0 := by
  simp [runPref]

private lemma runPref_succ {L : ℕ} (a c : Fin L → ℕ) {m : ℕ} (hm : m < L) :
    runPref a c (m + 1) = runPref a c m + (a ⟨m, hm⟩ + c ⟨m, hm⟩) := by
  have hfilt : (Finset.univ.filter fun u : Fin L ↦ u.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun u : Fin L ↦ u.1 < m) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [runPref, hfilt, Finset.sum_insert, add_comm]
  · rfl
  · simp

private lemma runPref_L {L : ℕ} (a c : Fin L → ℕ) :
    runPref a c L = ∑ u : Fin L, (a u + c u) := by
  have hfilt : (Finset.univ.filter fun u : Fin L ↦ u.1 < L) = Finset.univ := by
    ext u; simp
  rw [runPref, hfilt]

private lemma runPref_mono {L : ℕ} (a c : Fin L → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    runPref a c m₁ ≤ runPref a c m₂ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  omega

private lemma exists_runBlock_of_lt {L : ℕ} (a c : Fin L → ℕ) {t : ℕ} (ht : t < runPref a c L) :
    ∃ m : Fin L, runPref a c m.1 ≤ t ∧ t < runPref a c (m.1 + 1) := by
  induction L with
  | zero => simp [runPref] at ht
  | succ L ih =>
    by_cases hlt : t < runPref a c L
    · obtain ⟨m, hm1, hm2⟩ := ih (fun u ↦ a u.castSucc) (fun u ↦ c u.castSucc) (by
        have heq : runPref (fun u : Fin L ↦ a u.castSucc) (fun u : Fin L ↦ c u.castSucc) L =
            runPref a c L := by
          refine Finset.sum_bij (fun u _ ↦ u.castSucc)
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
            (fun v hv ↦ ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩,
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩⟩)
            (fun _ _ ↦ rfl)
        rwa [heq])
      have hconv (s : ℕ) (hs : s ≤ L) :
          runPref (fun u : Fin L ↦ a u.castSucc) (fun u : Fin L ↦ c u.castSucc) s =
            runPref a c s := by
        refine Finset.sum_bij (fun u _ ↦ u.castSucc)
          (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
          (fun v hv ↦ by
            have hv' : v.1 < s := (Finset.mem_filter.mp hv).2
            exact ⟨⟨v.1, by omega⟩,
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩, rfl⟩⟩)
          (fun _ _ ↦ rfl)
      rw [hconv m.1 m.2.le] at hm1
      rw [hconv (m.1 + 1) m.2] at hm2
      exact ⟨m.castSucc, hm1, hm2⟩
    · exact ⟨⟨L, Nat.lt_succ_self L⟩, Nat.not_lt.mp hlt, ht⟩

private def onePos {k L : ℕ} (a c : Fin L → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun t : Fin k ↦
    ∃ m : Fin L, runPref a c m.1 ≤ t.1 ∧ t.1 < runPref a c m.1 + a m

private def subsetOfRuns {k L : ℕ} (r₀ : Fin k) (a c : Fin L → ℕ) : Finset (Fin k) :=
  (onePos a c).image fun t : Fin k ↦ shiftFrom r₀ t.1

/-- Finset of length-`k` subsets of size `l` whose cyclic zero-runs have total count `L` and
`j` runs of size `1`. -/
noncomputable def runSubsets (k l L j : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun S : Finset (Fin k) ↦
    S.card = l ∧
    (cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).card = L ∧
    ((cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).filter fun r ↦
      cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card = j

@[simp, grind =]
theorem mem_runSubsets {k l L j : ℕ} (S : Finset (Fin k)) :
    S ∈ runSubsets k l L j ↔
      S.card = l ∧
      (cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).card = L ∧
      ((cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).filter fun r ↦
        cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card = j := by
  simp [runSubsets]

/-- **Appendix Enumeration (`D_j(k, l, L)`)**: For `1 ≤ L ≤ l`, `j < L`, and `l + L < k`, the
number of subsets `S ⊆ Fin k` of cardinality `l` having `L` maximal cyclic runs of complement
elements with `j` runs of size `1` equals `threeSymbolRunCount k l L j`. -/
theorem card_subsets_with_runs {k l L j : ℕ}
    (hL : 1 ≤ L) (hLl : L ≤ l) (hjL : j < L) (hkl : l + L < k) :
    (runSubsets k l L j).card = threeSymbolRunCount k l L j := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hne_pos : NeZero k := ⟨hk0⟩
  let marked := (runSubsets k l L j).biUnion fun S ↦
    (cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).image fun r₀ ↦ (S, r₀)
  have hmarked_lhs : marked.card = L * (runSubsets k l L j).card := by
    rw [Finset.card_biUnion]
    · calc ∑ S ∈ runSubsets k l L j,
            ((cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).image fun r₀ ↦ (S, r₀)).card
          = ∑ S ∈ runSubsets k l L j,
              (cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).card :=
            Finset.sum_congr rfl fun S _ ↦
              Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
        _ = ∑ _S ∈ runSubsets k l L j, L :=
            Finset.sum_congr rfl fun S hS ↦ (Finset.mem_filter.mp hS).2.2.1
        _ = L * (runSubsets k l L j).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨r₁, -, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨r₂, -, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  let RHS := (Finset.univ : Finset (Fin k)) ×ˢ
    (posComps l L ×ˢ ((posComps (k - l) L).filter fun c ↦
      (Finset.univ.filter fun r : Fin L ↦ c r = 1).card = j))
  have hbij : RHS.card = marked.card := by
    refine Finset.card_bij (fun (p : Fin k × (Fin L → ℕ) × (Fin L → ℕ)) _ ↦
      (subsetOfRuns p.1 p.2.1 p.2.2, p.1)) ?_ ?_ ?_
    · rintro ⟨r₀, a, c⟩ hp
      rcases Finset.mem_product.mp hp with ⟨_, hprod2⟩
      rcases Finset.mem_product.mp hprod2 with ⟨ha_mem, hc_filt⟩
      have ha_pos : ∀ m : Fin L, 1 ≤ a m := fun m ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha_mem).1 m)).1
      have ha_sum : ∑ m : Fin L, a m = l := (Finset.mem_filter.mp ha_mem).2
      have hc_mem := (Finset.mem_filter.mp hc_filt).1
      have hc_j := (Finset.mem_filter.mp hc_filt).2
      have hc_pos : ∀ m : Fin L, 1 ≤ c m := fun m ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc_mem).1 m)).1
      have hc_sum : ∑ m : Fin L, c m = k - l := (Finset.mem_filter.mp hc_mem).2
      have htot_k : runPref a c L = k := by
        rw [runPref_L, Finset.sum_add_distrib, ha_sum, hc_sum]; omega
      let S := subsetOfRuns r₀ a c
      have hmem_S_iff {t : ℕ} (ht : t < k) :
          shiftFrom r₀ t ∈ S ↔ ⟨t, ht⟩ ∈ onePos a c := by
        simp only [S, subsetOfRuns, Finset.mem_image]
        exact ⟨fun ⟨t', ht', heq⟩ ↦ (shiftFrom_inj_lt r₀ t'.2 ht heq) ▸ ht',
          fun ht' ↦ ⟨⟨t, ht⟩, ht', rfl⟩⟩
      have hone_disj : ∀ m₁ m₂ : Fin L, m₁ ≠ m₂ →
          Disjoint (Finset.Ico (runPref a c m₁.1) (runPref a c m₁.1 + a m₁))
            (Finset.Ico (runPref a c m₂.1) (runPref a c m₂.1 + a m₂)) := by
        intro m₁ m₂ hne
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_Ico] at ht1 ht2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hstep : runPref a c (m₁.1 + 1) ≤ runPref a c m₂.1 := runPref_mono a c hlt
          rw [runPref_succ a c m₁.2] at hstep
          simp only [Fin.eta] at hstep
          have := hc_pos m₁; omega
        · have hstep : runPref a c (m₂.1 + 1) ≤ runPref a c m₁.1 := runPref_mono a c hgt
          rw [runPref_succ a c m₂.2] at hstep
          simp only [Fin.eta] at hstep
          have := hc_pos m₂; omega
      have hone_part : (onePos (k := k) a c).image Fin.val =
          Finset.univ.biUnion fun m : Fin L ↦
            Finset.Ico (runPref a c m.1) (runPref a c m.1 + a m) := by
        ext t
        simp only [onePos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨t, ht⟩, ⟨m, hm1, hm2⟩, rfl⟩
          exact ⟨m, hm1, hm2⟩
        · rintro ⟨m, hm1, hm2⟩
          have hlt_k : t < k := by
            have hle : runPref a c (m.1 + 1) ≤ runPref a c L := runPref_mono a c m.2
            rw [runPref_succ a c m.2, htot_k] at hle
            simp only [Fin.eta] at hle
            omega
          exact ⟨⟨t, hlt_k⟩, ⟨m, hm1, hm2⟩, rfl⟩
      have hS_card : S.card = l := by
        dsimp only [S, subsetOfRuns]
        rw [Finset.card_image_of_injective _
            (fun t₁ t₂ h ↦ Fin.ext (shiftFrom_inj_lt r₀ t₁.2 t₂.2 h)),
          ← Finset.card_image_of_injective _ Fin.val_injective, hone_part, Finset.card_biUnion]
        · simp_rw [Nat.card_Ico, Nat.add_sub_cancel_left]
          exact ha_sum
        · intro m₁ _ m₂ _ hne
          exact hone_disj m₁ m₂ hne
      let endOf (m : Fin L) : Fin k :=
        shiftFrom r₀ (runPref a c m.1 + a m + c m - 1)
      have hend_lt (m : Fin L) : runPref a c m.1 + a m + c m - 1 < k := by
        have hle : runPref a c (m.1 + 1) ≤ runPref a c L := runPref_mono a c m.2
        rw [runPref_succ a c m.2, htot_k] at hle
        simp only [Fin.eta] at hle
        have := ha_pos m; have := hc_pos m; omega
      have hend_inj : Function.Injective endOf := by
        intro m₁ m₂ heq
        have hv := shiftFrom_inj_lt r₀ (hend_lt m₁) (hend_lt m₂) heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hstep := runPref_mono a c hlt
          rw [runPref_succ a c m₁.2] at hstep
          simp only [Fin.eta] at hstep
          have := ha_pos m₁; have := hc_pos m₁; have := ha_pos m₂; have := hc_pos m₂; omega
        · have hstep := runPref_mono a c hgt
          rw [runPref_succ a c m₂.2] at hstep
          simp only [Fin.eta] at hstep
          have := ha_pos m₁; have := hc_pos m₁; have := ha_pos m₂; have := hc_pos m₂; omega
      have hnot_one_of_zero {m : Fin L} {t : ℕ}
          (ht1 : runPref a c m.1 + a m ≤ t) (ht2 : t < runPref a c (m.1 + 1)) :
          ∀ m' : Fin L, ¬ (runPref a c m'.1 ≤ t ∧ t < runPref a c m'.1 + a m') := by
        intro m' ⟨h1, h2⟩
        rw [runPref_succ a c m.2] at ht2
        simp only [Fin.eta] at ht2
        rcases lt_or_ge m'.1 m.1 with hlt | hge
        · have hstep := runPref_mono a c hlt
          rw [runPref_succ a c m'.2] at hstep
          simp only [Fin.eta] at hstep
          have := hc_pos m'; omega
        · rcases eq_or_lt_of_le hge with heq | hgt
          · have hm_eq : m' = m := Fin.ext heq.symm
            subst hm_eq; omega
          · have hstep := runPref_mono a c hgt
            rw [runPref_succ a c m.2] at hstep
            simp only [Fin.eta] at hstep
            omega
      have hend_mem (m : Fin L) :
          endOf m ∈ cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) := by
        rw [mem_cyclicZeroRunEndpoints]
        have hpos_m := hend_lt m
        refine ⟨?_, ?_⟩
        · simp only [indVec, decide_eq_false_iff_not]
          rw [hmem_S_iff hpos_m]
          simp only [onePos, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          refine hnot_one_of_zero (m := m) ?_ ?_
          · have := hc_pos m; omega
          · rw [runPref_succ a c m.2]; simp only [Fin.eta]; have := hc_pos m; omega
        · rw [cyclicShiftPerm_shiftFrom]
          by_cases hlast : m.1 + 1 = L
          · have hsucc_eq : runPref a c m.1 + a m + c m - 1 + 1 = k := by
              have h1 : runPref a c (m.1 + 1) = k := by rw [hlast, htot_k]
              rw [runPref_succ a c m.2] at h1
              simp only [Fin.eta] at h1
              have := hc_pos m; omega
            rw [hsucc_eq]
            have hk_eq : shiftFrom r₀ k = shiftFrom r₀ 0 := by
              refine Fin.ext ?_
              rw [shiftFrom_val, shiftFrom_val, show r₀.1 + (k + 1) = (r₀.1 + 1) + k by ring,
                Nat.add_mod_right]
            rw [hk_eq]
            simp only [indVec, ne_eq, decide_eq_false_iff_not, not_not,
              hmem_S_iff (Nat.pos_of_ne_zero hk0), onePos, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨⟨0, hL⟩, by simp [runPref_zero], by
              simpa [runPref_zero] using Nat.pos_of_ne_zero (by have := ha_pos ⟨0, hL⟩; omega)⟩
          · have hm1_lt : m.1 + 1 < L := by omega
            have hsucc_eq : runPref a c m.1 + a m + c m - 1 + 1 = runPref a c (m.1 + 1) := by
              rw [runPref_succ a c m.2]; simp only [Fin.eta]; have := hc_pos m; omega
            rw [hsucc_eq]
            have hlt_k : runPref a c (m.1 + 1) < k := by
              have hle : runPref a c (m.1 + 2) ≤ runPref a c L := runPref_mono a c hm1_lt
              rw [runPref_succ a c hm1_lt, htot_k] at hle
              have := ha_pos ⟨m.1 + 1, hm1_lt⟩; have := hc_pos ⟨m.1 + 1, hm1_lt⟩; omega
            simp only [indVec, ne_eq, decide_eq_false_iff_not, not_not, hmem_S_iff hlt_k,
              onePos, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨m.1 + 1, hm1_lt⟩, le_rfl, ?_⟩
            dsimp only
            have := ha_pos ⟨m.1 + 1, hm1_lt⟩; omega
      have hE_eq : cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) =
          Finset.univ.image endOf := by
        ext q
        constructor
        · intro hq
          rw [mem_cyclicZeroRunEndpoints] at hq
          obtain ⟨⟨t, ht⟩, rfl⟩ := shiftFrom_surj r₀ q
          obtain ⟨m, hm1, hm2⟩ := exists_runBlock_of_lt a c (by rwa [htot_k])
          have ht_ge : runPref a c m.1 + a m ≤ t := by
            by_contra hlt
            push Not at hlt
            have hin : shiftFrom r₀ t ∈ S := (hmem_S_iff ht).mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, hm1, hlt⟩⟩)
            simp [indVec, hin] at hq
          have ht_eq : t = runPref a c m.1 + a m + c m - 1 := by
            by_contra hne
            have hm2' := hm2
            rw [runPref_succ a c m.2] at hm2'
            simp only [Fin.eta] at hm2'
            have ht1_lt : t + 1 < runPref a c (m.1 + 1) := by
              rw [runPref_succ a c m.2]; simp only [Fin.eta]; omega
            have ht1_k : t + 1 < k := by
              have hle := runPref_mono a c m.2
              rw [runPref_succ a c m.2, htot_k] at hle
              simp only [Fin.eta] at hle
              omega
            have hnot_in : shiftFrom r₀ (t + 1) ∉ S := by
              rw [hmem_S_iff ht1_k]
              simp only [onePos, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
              exact hnot_one_of_zero (by omega) ht1_lt
            have hshift := hq.2
            rw [cyclicShiftPerm_shiftFrom] at hshift
            simp [indVec, hnot_in] at hshift
          exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, by simp [endOf, ht_eq]⟩
        · rintro hq
          rcases Finset.mem_image.mp hq with ⟨m, -, rfl⟩
          exact hend_mem m
      have hE_card : (cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).card = L := by
        rw [hE_eq, Finset.card_image_of_injective _ hend_inj, Finset.card_univ, Fintype.card_fin]
      have hlen_end (m : Fin L) :
          cyclicZeroRunLengths (indVec S) (fun _ ↦ false) (endOf m) = c m := by
        have hS_ne : indVec S ≠ fun _ ↦ false := by
          intro heq
          have h0 : shiftFrom r₀ 0 ∈ S := (hmem_S_iff (Nat.pos_of_ne_zero hk0)).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hL⟩, by simp [runPref_zero],
              by simpa [runPref_zero] using Nat.pos_of_ne_zero (by have := ha_pos ⟨0, hL⟩; omega)⟩⟩)
          have h0f := congrFun heq (shiftFrom r₀ 0)
          simp [indVec, h0] at h0f
        refine cyclicZeroRunLengths_eq_of_spec hS_ne (endOf m) (c m) ?_ ?_
        · have hcm_le : c m ≤ runPref a c m.1 + a m + c m - 1 := by
            have := ha_pos m; have := hc_pos m; omega
          dsimp only [endOf]
          rw [inv_pow_shiftFrom r₀ hcm_le]
          have hpos_one : runPref a c m.1 + a m + c m - 1 - c m = runPref a c m.1 + a m - 1 := by
            have := ha_pos m; have := hc_pos m; omega
          rw [hpos_one]
          have hlt_k : runPref a c m.1 + a m - 1 < k := by
            have := hend_lt m; have := hc_pos m; omega
          simp only [indVec, ne_eq, decide_eq_false_iff_not, not_not, hmem_S_iff hlt_k, onePos,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨m, by have := ha_pos m; omega, by have := ha_pos m; omega⟩
        · intro d hd
          have hd_le : d ≤ runPref a c m.1 + a m + c m - 1 := by
            have := ha_pos m; omega
          dsimp only [endOf]
          rw [inv_pow_shiftFrom r₀ hd_le]
          have hlt_k : runPref a c m.1 + a m + c m - 1 - d < k :=
            lt_of_le_of_lt (Nat.sub_le _ _) (hend_lt m)
          simp only [indVec, decide_eq_false_iff_not, hmem_S_iff hlt_k, onePos,
            Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          refine hnot_one_of_zero (m := m) ?_ ?_
          · have := hc_pos m; omega
          · rw [runPref_succ a c m.2]; simp only [Fin.eta]; have := hc_pos m; omega
      have hcnt1 : ((cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).filter fun r ↦
          cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card = j := by
        rw [hE_eq, Finset.filter_image, Finset.card_image_of_injective _ hend_inj]
        simp_rw [hlen_end]
        exact hc_j
      have hS_in : S ∈ runSubsets k l L j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, hE_card, hcnt1⟩
      have hr₀_in : r₀ ∈ cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) := by
        have hlast : endOf ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ = r₀ := by
          dsimp only [endOf]
          have h1 : runPref a c (L - 1) + a ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ +
              c ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ = k := by
            rw [add_assoc, ← runPref_succ a c (Nat.sub_lt hL zero_lt_one),
              Nat.sub_add_cancel hL, htot_k]
          rw [h1, shiftFrom_k_sub_one]
        rw [← hlast]
        exact hend_mem ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
      exact Finset.mem_biUnion.mpr ⟨S, hS_in, Finset.mem_image.mpr ⟨r₀, hr₀_in, rfl⟩⟩
    · rintro ⟨r₀, a, c⟩ hp₁ ⟨r₀', a', c'⟩ hp₂ heq
      have hr_eq : r₀ = r₀' := (Prod.mk.inj heq).2
      subst hr_eq
      have hS_eq : subsetOfRuns r₀ a c = subsetOfRuns r₀ a' c' := (Prod.mk.inj heq).1
      rcases Finset.mem_product.mp hp₁ with ⟨_, hprod1⟩
      rcases Finset.mem_product.mp hprod1 with ⟨ha1_mem, hc1_filt⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, hprod2⟩
      rcases Finset.mem_product.mp hprod2 with ⟨ha2_mem, hc2_filt⟩
      have ha1_pos : ∀ m : Fin L, 1 ≤ a m := fun m ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha1_mem).1 m)).1
      have ha1_sum : ∑ m : Fin L, a m = l := (Finset.mem_filter.mp ha1_mem).2
      have hc1_mem := (Finset.mem_filter.mp hc1_filt).1
      have hc1_pos : ∀ m : Fin L, 1 ≤ c m := fun m ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc1_mem).1 m)).1
      have hc1_sum : ∑ m : Fin L, c m = k - l := (Finset.mem_filter.mp hc1_mem).2
      have ha2_pos : ∀ m : Fin L, 1 ≤ a' m := fun m ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha2_mem).1 m)).1
      have ha2_sum : ∑ m : Fin L, a' m = l := (Finset.mem_filter.mp ha2_mem).2
      have hc2_mem := (Finset.mem_filter.mp hc2_filt).1
      have hc2_pos : ∀ m : Fin L, 1 ≤ c' m := fun m ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc2_mem).1 m)).1
      have hc2_sum : ∑ m : Fin L, c' m = k - l := (Finset.mem_filter.mp hc2_mem).2
      have htot1 : runPref a c L = k := by
        rw [runPref_L, Finset.sum_add_distrib, ha1_sum, hc1_sum]; omega
      have htot2 : runPref a' c' L = k := by
        rw [runPref_L, Finset.sum_add_distrib, ha2_sum, hc2_sum]; omega
      have hone_eq : onePos (k := k) a c = onePos (k := k) a' c' := by
        ext t
        have h1 : shiftFrom r₀ t.1 ∈ subsetOfRuns r₀ a c ↔
            shiftFrom r₀ t.1 ∈ subsetOfRuns r₀ a' c' := by rw [hS_eq]
        simp only [subsetOfRuns, Finset.mem_image] at h1
        exact ⟨fun ht ↦ by
          obtain ⟨t', ht', heqt⟩ := h1.mp ⟨t, ht, rfl⟩
          rwa [← Fin.ext (shiftFrom_inj_lt r₀ t'.2 t.2 heqt)],
          fun ht ↦ by
          obtain ⟨t', ht', heqt⟩ := h1.mpr ⟨t, ht, rfl⟩
          rwa [← Fin.ext (shiftFrom_inj_lt r₀ t'.2 t.2 heqt)]⟩
      have hstep : ∀ s ≤ L, runPref a c s = runPref a' c' s ∧
          ∀ (m : Fin L), m.1 < s → a m = a' m ∧ c m = c' m := by
        intro s hs
        induction s with
        | zero => exact ⟨by simp [runPref_zero], fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
        | succ s ih =>
          obtain ⟨hpref_s, hprev⟩ := ih (Nat.le_of_succ_le hs)
          let m : Fin L := ⟨s, hs⟩
          have hnotin1 {x : ℕ} (hx1 : runPref a c s + a m ≤ x) (hx2 : x < runPref a c (s + 1)) :
              ∀ m' : Fin L, ¬ (runPref a c m'.1 ≤ x ∧ x < runPref a c m'.1 + a m') := by
            intro m' ⟨h1, h2⟩
            rw [runPref_succ a c hs] at hx2
            dsimp only [m] at hx1 ⊢
            rcases lt_or_ge m'.1 s with hlt | hge
            · have hst := runPref_mono a c hlt; rw [runPref_succ a c m'.2] at hst
              simp only [Fin.eta] at hst
              have := hc1_pos m'; omega
            · rcases eq_or_lt_of_le hge with heq | hgt
              · have hm' : m' = m := Fin.ext heq.symm; subst hm'; dsimp only [m] at *; omega
              · have hst := runPref_mono a c hgt; rw [runPref_succ a c hs] at hst; omega
          have hnotin2 {x : ℕ} (hx1 : runPref a' c' s + a' m ≤ x)
              (hx2 : x < runPref a' c' (s + 1)) :
              ∀ m' : Fin L, ¬ (runPref a' c' m'.1 ≤ x ∧ x < runPref a' c' m'.1 + a' m') := by
            intro m' ⟨h1, h2⟩
            rw [runPref_succ a' c' hs] at hx2
            dsimp only [m] at hx1 ⊢
            rcases lt_or_ge m'.1 s with hlt | hge
            · have hst := runPref_mono a' c' hlt; rw [runPref_succ a' c' m'.2] at hst
              simp only [Fin.eta] at hst
              have := hc2_pos m'; omega
            · rcases eq_or_lt_of_le hge with heq | hgt
              · have hm' : m' = m := Fin.ext heq.symm; subst hm'; dsimp only [m] at *; omega
              · have hst := runPref_mono a' c' hgt; rw [runPref_succ a' c' hs] at hst; omega
          have ha_eq : a m = a' m := by
            have hcm1 := hc1_pos m
            have hcm2 := hc2_pos m
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · let x := runPref a c s + a m
              have hx_k : x < k := by
                have := runPref_mono a c hs; rw [runPref_succ a c hs, htot1] at this
                dsimp only [x, m] at *; omega
              have hx_in2 : ⟨x, hx_k⟩ ∈ onePos a' c' :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m,
                  by dsimp only [x, m] at *; omega, by dsimp only [x, m] at *; omega⟩⟩
              rw [← hone_eq] at hx_in2
              rcases (Finset.mem_filter.mp hx_in2).2 with ⟨m', hm'1, hm'2⟩
              dsimp only [x] at hm'1 hm'2
              exact hnotin1 le_rfl (by rw [runPref_succ a c hs]; dsimp only [m] at *; omega)
                m' ⟨hm'1, hm'2⟩
            · let x := runPref a' c' s + a' m
              have hx_k : x < k := by
                have := runPref_mono a' c' hs; rw [runPref_succ a' c' hs, htot2] at this
                dsimp only [x, m] at *; omega
              have hx_in1 : ⟨x, hx_k⟩ ∈ onePos a c :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m,
                  by dsimp only [x, m] at *; omega, by dsimp only [x, m] at *; omega⟩⟩
              rw [hone_eq] at hx_in1
              rcases (Finset.mem_filter.mp hx_in1).2 with ⟨m', hm'1, hm'2⟩
              dsimp only [x] at hm'1 hm'2
              exact hnotin2 le_rfl (by rw [runPref_succ a' c' hs]; dsimp only [m] at *; omega)
                m' ⟨hm'1, hm'2⟩
          have hc_eq : c m = c' m := by
            by_cases hlast : s + 1 = L
            · have h1 : runPref a c (s + 1) = k := by rw [hlast, htot1]
              have h2 : runPref a' c' (s + 1) = k := by rw [hlast, htot2]
              rw [runPref_succ a c hs] at h1
              rw [runPref_succ a' c' hs] at h2
              dsimp only [m] at ha_eq ⊢
              omega
            · have hs1_lt : s + 1 < L := by omega
              let m1 : Fin L := ⟨s + 1, hs1_lt⟩
              have ham1 := ha1_pos m1
              have ham2 := ha2_pos m1
              have hcm1' := hc1_pos m1
              have hcm2' := hc2_pos m1
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · let x := runPref a c (s + 1)
                have hx_k : x < k := by
                  have := runPref_mono a c hs1_lt; rw [runPref_succ a c hs1_lt, htot1] at this
                  dsimp only [x, m1] at *; omega
                have hx_in1 : ⟨x, hx_k⟩ ∈ onePos a c :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m1, le_rfl,
                    by dsimp only [x, m1] at *; omega⟩⟩
                rw [hone_eq] at hx_in1
                rcases (Finset.mem_filter.mp hx_in1).2 with ⟨m', hm'1, hm'2⟩
                dsimp only [x] at hm'1 hm'2
                have hx_ge : runPref a' c' s + a' m ≤ x := by
                  dsimp only [x, m] at *; rw [runPref_succ a c hs]; omega
                have hx_lt : x < runPref a' c' (s + 1) := by
                  dsimp only [x, m] at *; rw [runPref_succ a c hs, runPref_succ a' c' hs]; omega
                exact hnotin2 hx_ge hx_lt m' ⟨hm'1, hm'2⟩
              · let x := runPref a' c' (s + 1)
                have hx_k : x < k := by
                  have := runPref_mono a' c' hs1_lt; rw [runPref_succ a' c' hs1_lt, htot2] at this
                  dsimp only [x, m1] at *; omega
                have hx_in2 : ⟨x, hx_k⟩ ∈ onePos a' c' :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m1, le_rfl,
                    by dsimp only [x, m1] at *; omega⟩⟩
                rw [← hone_eq] at hx_in2
                rcases (Finset.mem_filter.mp hx_in2).2 with ⟨m', hm'1, hm'2⟩
                dsimp only [x] at hm'1 hm'2
                have hx_ge : runPref a c s + a m ≤ x := by
                  dsimp only [x, m] at *; rw [runPref_succ a' c' hs]; omega
                have hx_lt : x < runPref a c (s + 1) := by
                  dsimp only [x, m] at *; rw [runPref_succ a c hs, runPref_succ a' c' hs]; omega
                exact hnotin1 hx_ge hx_lt m' ⟨hm'1, hm'2⟩
          refine ⟨?_, ?_⟩
          · rw [runPref_succ a c hs, runPref_succ a' c' hs, hpref_s, ha_eq, hc_eq]
          · intro u hu
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
            · exact hprev u hlt
            · have hu_eq : u = m := Fin.ext heq
              subst hu_eq
              exact ⟨ha_eq, hc_eq⟩
      obtain ⟨_, hall⟩ := hstep L le_rfl
      have ha_fun : a = a' := funext fun m ↦ (hall m m.2).1
      have hc_fun : c = c' := funext fun m ↦ (hall m m.2).2
      subst ha_fun; subst hc_fun; rfl
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨S, hS, hr₀_mem⟩
      rcases Finset.mem_image.mp hr₀_mem with ⟨r₀, hr₀E, rfl⟩
      have hS_card : S.card = l := (Finset.mem_filter.mp hS).2.1
      have hE_card : (cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).card = L :=
        (Finset.mem_filter.mp hS).2.2.1
      have hcnt1 : ((cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)).filter fun r ↦
          cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card = j :=
        (Finset.mem_filter.mp hS).2.2.2
      have hS_ne : indVec S ≠ fun _ ↦ false := by
        intro heq
        have hr₀_eq := ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) r₀).mp hr₀E).2
        rw [heq] at hr₀_eq
        exact hr₀_eq rfl
      let E := cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)
      let endPts : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ shiftFrom r₀ t.1 ∈ E
      have hendPts_card : endPts.card = L := by
        have hbij_e : endPts.card = E.card :=
          Finset.card_bij (fun (t : Fin k) _ ↦ shiftFrom r₀ t.1)
            (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
            (fun t₁ _ t₂ _ h ↦ Fin.ext (shiftFrom_inj_lt r₀ t₁.2 t₂.2 h))
            (fun q hq ↦ by
              obtain ⟨t, rfl⟩ := shiftFrom_surj r₀ q
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
        exact hbij_e.trans hE_card
      let iso : Fin L ≃o endPts := endPts.orderIsoOfFin hendPts_card
      let e : Fin L → ℕ := fun m ↦ (iso m).1.1
      have he_lt_k (m : Fin L) : e m < k := (iso m).1.2
      have he_mem (m : Fin L) : shiftFrom r₀ (e m) ∈ E :=
        (Finset.mem_filter.mp (iso m).2).2
      have he_strict : StrictMono e := fun m₁ m₂ hm ↦ iso.strictMono hm
      have he_last : e ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ = k - 1 := by
        have hk1_mem : ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one⟩ ∈ endPts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change shiftFrom r₀ (k - 1) ∈ E
            rw [shiftFrom_k_sub_one]; exact hr₀E⟩
        let m_last := iso.symm ⟨⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one⟩, hk1_mem⟩
        have hm_val : e m_last = k - 1 :=
          congrArg (fun x : endPts ↦ x.1.1) (iso.apply_symm_apply
            ⟨⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one⟩, hk1_mem⟩)
        have hm_last_eq : m_last = ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ := by
          apply le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt m_last.2))
          by_contra hlt
          push Not at hlt
          have hgt := he_strict hlt
          have hle_k1 : e ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ ≤ k - 1 :=
            Nat.le_sub_one_of_lt (he_lt_k _)
          omega
        rwa [hm_last_eq] at hm_val
      let c : Fin L → ℕ := fun m ↦
        cyclicZeroRunLengths (indVec S) (fun _ ↦ false) (shiftFrom r₀ (e m))
      let prevEnd (m : Fin L) : ℕ := if hm : m.1 = 0 then 0 else e ⟨m.1 - 1, by omega⟩ + 1
      let a : Fin L → ℕ := fun m ↦ e m + 1 - c m - prevEnd m
      have hc_pos (m : Fin L) : 1 ≤ c m := cyclicZeroRunLengths_pos hS_ne (he_mem m)
      have hc_le_sub (m : Fin L) : c m ≤ e m + 1 - prevEnd m := by
        by_contra hgt
        push Not at hgt
        have hzero_contra (he_lt_cm : e m < c m) : False := by
          have h0_eq := cyclicZeroRunLengths_spec_eq hS_ne (shiftFrom r₀ (e m)) he_lt_cm
          rw [inv_pow_shiftFrom r₀ le_rfl, Nat.sub_self] at h0_eq
          have hr0_1 := ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) r₀).mp hr₀E).2
          have hsh0 : shiftFrom r₀ 0 = TauCeti.cyclicShiftPerm k r₀ := by
            simp [shiftFrom, pow_one]
          rw [hsh0] at h0_eq
          exact hr0_1 h0_eq
        by_cases hm0 : m.1 = 0
        · simp only [prevEnd, hm0, ↓reduceDIte] at hgt
          exact hzero_contra (by omega)
        · have hcm_le_em : c m ≤ e m + 1 := by
            by_contra hgt2
            push Not at hgt2
            exact hzero_contra (by omega)
          let m_prev : Fin L := ⟨m.1 - 1, by omega⟩
          have hprev_eq : prevEnd m = e m_prev + 1 := by
            simp only [prevEnd, hm0, ↓reduceDIte, m_prev]
          have he_prev_lt : e m_prev < e m :=
            he_strict (Fin.lt_def.mpr (by dsimp only [m_prev]; omega))
          have hd2 : e m - (e m_prev + 1) < c m := by omega
          have heq_succ := cyclicZeroRunLengths_spec_eq hS_ne (shiftFrom r₀ (e m)) hd2
          rw [inv_pow_shiftFrom r₀ (by omega : e m - (e m_prev + 1) ≤ e m)] at heq_succ
          have hsh_succ : shiftFrom r₀ (e m - (e m - (e m_prev + 1))) =
              TauCeti.cyclicShiftPerm k (shiftFrom r₀ (e m_prev)) := by
            rw [cyclicShiftPerm_shiftFrom]
            congr 1; omega
          rw [hsh_succ] at heq_succ
          exact ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)
            (shiftFrom r₀ (e m_prev))).mp (he_mem m_prev)).2 heq_succ
      have ha_pos (m : Fin L) : 1 ≤ a m := by
        have hspec := cyclicZeroRunLengths_spec_ne hS_ne (shiftFrom r₀ (e m))
        have hcm_le_em : c m ≤ e m := by
          have hsub := hc_le_sub m
          by_cases hm0 : m.1 = 0
          · simp only [prevEnd, hm0, ↓reduceDIte] at hsub
            by_contra hgt
            have hceq : c m = e m + 1 := by omega
            have h0_eq := cyclicZeroRunLengths_spec_eq hS_ne (shiftFrom r₀ (e m))
              (by change e m < c m; omega)
            rw [inv_pow_shiftFrom r₀ le_rfl, Nat.sub_self] at h0_eq
            have hr0_1 := ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) r₀).mp hr₀E).2
            have hsh0 : shiftFrom r₀ 0 = TauCeti.cyclicShiftPerm k r₀ := by
              simp [shiftFrom, pow_one]
            rw [hsh0] at h0_eq
            exact hr0_1 h0_eq
          · have hprev_pos : 1 ≤ prevEnd m := by
              simp only [prevEnd, hm0, ↓reduceDIte]; omega
            omega
        rw [inv_pow_shiftFrom r₀ hcm_le_em] at hspec
        have hle_sub := hc_le_sub m
        dsimp only [a]
        by_cases hm0 : m.1 = 0
        · simp only [prevEnd, hm0, ↓reduceDIte] at hle_sub ⊢
          omega
        · let m_prev : Fin L := ⟨m.1 - 1, by omega⟩
          have hprev_eq : prevEnd m = e m_prev + 1 := by
            simp only [prevEnd, hm0, ↓reduceDIte, m_prev]
          have he_prev_lt : e m_prev < e m :=
            he_strict (Fin.lt_def.mpr (by dsimp only [m_prev]; omega))
          have hne_prev : e m - c m ≠ e m_prev := by
            intro heq_p
            rw [heq_p] at hspec
            exact hspec ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)
              (shiftFrom r₀ (e m_prev))).mp (he_mem m_prev)).1
          rw [hprev_eq] at hle_sub ⊢
          omega
      have hpref_eq : ∀ (s : ℕ) (hs : s ≤ L),
          runPref a c s = if hs0 : s = 0 then 0 else
            e ⟨s - 1, Nat.lt_of_lt_of_le
              (Nat.sub_lt (Nat.pos_of_ne_zero hs0) zero_lt_one) hs⟩ + 1 := by
        intro s hs
        induction s with
        | zero => simp [runPref_zero]
        | succ s ih =>
          rw [runPref_succ a c hs, ih (Nat.le_of_succ_le hs)]
          have hle := hc_le_sub ⟨s, hs⟩
          by_cases hs0 : s = 0
          · simp only [hs0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, a, prevEnd] at hle ⊢
            omega
          · have he_lt : e ⟨s - 1, Nat.lt_of_lt_of_le
                (Nat.sub_lt (Nat.pos_of_ne_zero hs0) zero_lt_one)
                (Nat.le_of_succ_le hs)⟩ < e ⟨s, hs⟩ :=
              he_strict (Fin.lt_def.mpr (by simp; omega))
            simp only [hs0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, a, prevEnd] at hle ⊢
            omega
      have htot : runPref a c L = k := by
        rw [hpref_eq L le_rfl, dite_eq_right (fun h ↦ absurd h (by omega)), he_last,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      have hU_eq : (Finset.univ.filter fun t' : Fin k ↦ shiftFrom r₀ t'.1 ∈ S) = onePos a c := by
        ext ⟨t', ht'⟩
        simp only [onePos, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨m, hm1, hm2⟩ := exists_runBlock_of_lt a c (by rwa [htot])
        have hx_eq_em : runPref a c m.1 + a m = e m + 1 - c m := by
          have hle := hc_le_sub m
          rw [hpref_eq m.1 m.2.le]
          by_cases hm0 : m.1 = 0
          · simp [hm0, a, prevEnd] at hle ⊢
          · have he_lt : e ⟨m.1 - 1, Nat.lt_of_lt_of_le
                (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
                m.2.le⟩ < e m := he_strict (Fin.lt_def.mpr (by simp; omega))
            simp [hm0, a, prevEnd] at hle ⊢; omega
        have hsucc_eq : runPref a c (m.1 + 1) = e m + 1 := by
          rw [hpref_eq (m.1 + 1) m.2, dite_eq_right (fun h ↦ absurd h (by omega))]
          rfl
        have hblock_in : ∀ x, runPref a c m.1 ≤ x → x < runPref a c m.1 + a m →
            shiftFrom r₀ x ∈ S := by
          intro x hx1 hx2
          by_contra hx_notin
          have hx_le_top : x ≤ e m - c m := by have := hc_pos m; omega
          have htop_in : shiftFrom r₀ (e m - c m) ∈ S := by
            have hspec := cyclicZeroRunLengths_spec_ne hS_ne (shiftFrom r₀ (e m))
            have hcm_le : c m ≤ e m := by
              have := ha_pos m; have := hc_pos m; omega
            rw [inv_pow_shiftFrom r₀ hcm_le] at hspec
            simp only [indVec, ne_eq, decide_eq_false_iff_not, not_not] at hspec
            exact hspec
          have hex_in : ∃ d : ℕ, shiftFrom r₀ (x + d) ∈ S := ⟨e m - c m - x, by
            rw [show x + (e m - c m - x) = e m - c m by omega]; exact htop_in⟩
          let d₀ := Nat.find hex_in
          have hd₀_pos : 1 ≤ d₀ := by
            by_contra h0
            have hz : d₀ = 0 := by omega
            have hspec0 := Nat.find_spec hex_in
            change shiftFrom r₀ (x + d₀) ∈ S at hspec0
            rw [hz, add_zero] at hspec0
            exact hx_notin hspec0
          have hd₀_le : d₀ ≤ e m - c m - x := Nat.find_min' hex_in (by
            rw [show x + (e m - c m - x) = e m - c m by omega]; exact htop_in)
          have hprev_out : shiftFrom r₀ (x + d₀ - 1) ∉ S := by
            have hlt_d : x + d₀ - 1 - x < d₀ := by omega
            have hm_min := Nat.find_min hex_in hlt_d
            rwa [show x + (x + d₀ - 1 - x) = x + d₀ - 1 by omega] at hm_min
          have hnext_in : shiftFrom r₀ (x + d₀) ∈ S := Nat.find_spec hex_in
          have hbound : x + d₀ - 1 < k := by
            have := he_lt_k m; have := hc_pos m; omega
          have hend_new : ⟨x + d₀ - 1, hbound⟩ ∈ endPts := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [mem_cyclicZeroRunEndpoints]
            refine ⟨by simp [indVec, hprev_out], ?_⟩
            rw [cyclicShiftPerm_shiftFrom, show x + d₀ - 1 + 1 = x + d₀ by omega]
            simp [indVec, hnext_in]
          let m' := iso.symm ⟨⟨x + d₀ - 1, hbound⟩, hend_new⟩
          have hm'_val : e m' = x + d₀ - 1 :=
            congrArg (fun z : endPts ↦ z.1.1)
              (iso.apply_symm_apply ⟨⟨x + d₀ - 1, hbound⟩, hend_new⟩)
          rcases lt_or_ge m'.1 m.1 with hlt | hge
          · have hst := runPref_mono a c hlt
            rw [hpref_eq (m'.1 + 1) (by omega), dite_eq_right (fun h ↦ absurd h (by omega))] at hst
            have : e m' + 1 ≤ runPref a c m.1 := hst
            omega
          · have hst := he_strict.monotone hge
            have := hc_pos m; omega
        have hblock_out : ∀ x, runPref a c m.1 + a m ≤ x → x < runPref a c (m.1 + 1) →
            shiftFrom r₀ x ∉ S := by
          intro x hx1 hx2
          have hd_lt : e m - x < c m := by have := hc_pos m; omega
          have heq0 := cyclicZeroRunLengths_spec_eq hS_ne (shiftFrom r₀ (e m)) hd_lt
          rw [inv_pow_shiftFrom r₀ (by omega : e m - x ≤ e m),
            Nat.sub_sub_self (by omega : x ≤ e m)] at heq0
          simp only [indVec, decide_eq_false_iff_not] at heq0
          exact heq0
        constructor
        · intro htS
          refine ⟨m, hm1, ?_⟩
          by_contra hge
          exact hblock_out t' (by omega) hm2 htS
        · rintro ⟨m', hm'1, hm'2⟩
          have hm_eq : m' = m := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have := runPref_mono a c hlt; rw [runPref_succ a c m'.2] at this
              simp only [Fin.eta] at this; have := hc_pos m'; omega
            · have := runPref_mono a c hgt; rw [runPref_succ a c m.2] at this
              simp only [Fin.eta] at this; have := hc_pos m; omega
          subst hm_eq
          exact hblock_in t' hm'1 hm'2
      have ha_sum : ∑ m : Fin L, a m = l := by
        let U := Finset.univ.filter fun t : Fin k ↦ shiftFrom r₀ t.1 ∈ S
        have hU_card : U.card = l := by
          have hbij_u : U.card = S.card :=
            Finset.card_bij (fun (t : Fin k) _ ↦ shiftFrom r₀ t.1)
              (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
              (fun t₁ _ t₂ _ h ↦ Fin.ext (shiftFrom_inj_lt r₀ t₁.2 t₂.2 h))
              (fun q hq ↦ by
                obtain ⟨t, rfl⟩ := shiftFrom_surj r₀ q
                exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          exact hbij_u.trans hS_card
        have hone_card : (onePos (k := k) a c).card = ∑ m : Fin L, a m := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          have hone_part : (onePos (k := k) a c).image Fin.val =
              Finset.univ.biUnion fun m : Fin L ↦
                Finset.Ico (runPref a c m.1) (runPref a c m.1 + a m) := by
            ext t
            simp only [onePos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨t, ht⟩, ⟨m, hm1, hm2⟩, rfl⟩
              exact ⟨m, hm1, hm2⟩
            · rintro ⟨m, hm1, hm2⟩
              have hlt_k : t < k := by
                have hle := runPref_mono a c m.2
                rw [htot, runPref_succ a c m.2] at hle
                simp only [Fin.eta] at hle
                omega
              exact ⟨⟨t, hlt_k⟩, ⟨m, hm1, hm2⟩, rfl⟩
          rw [hone_part, Finset.card_biUnion]
          · simp_rw [Nat.card_Ico, Nat.add_sub_cancel_left]
          · intro m₁ _ m₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            rw [Finset.mem_Ico] at ht1 ht2
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have := runPref_mono a c hlt; rw [runPref_succ a c m₁.2] at this
              simp only [Fin.eta] at this; have := hc_pos m₁; omega
            · have := runPref_mono a c hgt; rw [runPref_succ a c m₂.2] at this
              simp only [Fin.eta] at this; have := hc_pos m₂; omega
        rw [← hone_card, ← hU_eq, hU_card]
      have hc_sum : ∑ m : Fin L, c m = k - l := by
        have htot' := htot
        rw [runPref_L, Finset.sum_add_distrib, ha_sum] at htot'
        omega
      have hc_j : (Finset.univ.filter fun m : Fin L ↦ c m = 1).card = j := by
        have hbij_j : (Finset.univ.filter fun m : Fin L ↦ c m = 1).card =
            (E.filter fun r ↦ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card :=
          Finset.card_bij (fun (m : Fin L) _ ↦ shiftFrom r₀ (e m))
            (fun (m : Fin L) hm ↦ Finset.mem_filter.mpr ⟨he_mem m, (Finset.mem_filter.mp hm).2⟩)
            (fun (m₁ : Fin L) _ (m₂ : Fin L) _ h ↦
              he_strict.injective (shiftFrom_inj_lt r₀ (he_lt_k m₁) (he_lt_k m₂) h))
            (fun r hr ↦ by
              rcases Finset.mem_filter.mp hr with ⟨hrE, hr1⟩
              obtain ⟨t, rfl⟩ := shiftFrom_surj r₀ r
              have ht_end : t ∈ endPts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrE⟩
              let m := iso.symm ⟨t, ht_end⟩
              have hm_shift : shiftFrom r₀ (e m) = shiftFrom r₀ t.1 := by
                have := congrArg (fun x : endPts ↦ x.1) (iso.apply_symm_apply ⟨t, ht_end⟩)
                dsimp only [e, m]
                rw [this]
              refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hm_shift⟩
              dsimp only [c]
              rwa [hm_shift])
        exact hbij_j.trans hcnt1
      have hS_rec : subsetOfRuns r₀ a c = S := by
        ext q
        obtain ⟨t, rfl⟩ := shiftFrom_surj r₀ q
        simp only [subsetOfRuns, Finset.mem_image]
        constructor
        · rintro ⟨t', ht', heqt⟩
          rw [← shiftFrom_inj_lt r₀ t'.2 t.2 heqt]
          have ht'_mem : t' ∈ Finset.univ.filter fun t' : Fin k ↦ shiftFrom r₀ t'.1 ∈ S := by
            rwa [hU_eq]
          exact (Finset.mem_filter.mp ht'_mem).2
        · intro htS
          have ht_mem : t ∈ onePos a c := by
            rw [← hU_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS⟩
          exact ⟨t, ht_mem, rfl⟩
      refine ⟨(r₀, a, c), ?_, Prod.ext hS_rec rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun m ↦ Finset.mem_Icc.mpr ⟨ha_pos m, ?_⟩, ha_sum⟩
        calc a m ≤ ∑ m' : Fin L, a m' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
          _ = l := ha_sum
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun m ↦
            Finset.mem_Icc.mpr ⟨hc_pos m, ?_⟩, hc_sum⟩, hc_j⟩
        calc c m ≤ ∑ m' : Fin L, c m' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
          _ = k - l := hc_sum
  have hRHS_card : RHS.card =
      k * (Nat.choose (l - 1) (L - 1) *
        (Nat.choose (k - l - L - 1) (L - j - 1) * Nat.choose L j)) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      card_posComps l L hL (hL.trans hLl), card_unocc_compositions k l L j hL hjL hkl]
  have hL0 : L ≠ 0 := by omega
  have hcond : ¬ (L = 0 ∨ L ≤ j ∨ k ≤ l + L) := by omega
  rw [threeSymbolRunCount, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
  apply Nat.eq_div_of_mul_eq_left hL0
  rw [mul_comm _ L, ← hmarked_lhs, ← hbij, hRHS_card]
  ring

end CyclicRuns

end Papers.arxiv_2503_12894
