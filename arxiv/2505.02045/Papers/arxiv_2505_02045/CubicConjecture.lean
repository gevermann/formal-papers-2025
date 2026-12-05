module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On two conjectures about
   pattern avoidance of cyclic permutations", arXiv:2505.02045,
   https://arxiv.org/abs/2505.02045. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02045.SlicePlus1324
import Mathlib.Tactic.IntervalCases

/-!
# Section 4b: $\mathcal{A}_n^-$, the $r = 2$ Slice, and the Cubic Binomial Formula

This module completes Section 4 of Junyao Pan's *On two conjectures about pattern avoidance of
cyclic permutations* (`arXiv:2505.02045`), resolving the second half of Conjecture
`\label{pan1-1}`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02045.card_cyclicAvoidsSlice_1324_1423_two`:
  $|\mathcal{A}_n(1324, 1423; 213)\big|_2^2| = 2n - 6$ ($n \ge 4$).
- `Papers.arxiv_2505_02045.card_cyclicAvoidsSliceMinus`,
  `Papers.arxiv_2505_02045.card_cyclicAvoidsSliceMinus_top`,
  `Papers.arxiv_2505_02045.card_cyclicAvoidsSliceMinus_lt`,
  `Papers.arxiv_2505_02045.card_cyclicAvoidsSlice_1324_1423_top`:
  cardinalities of $\mathcal{A}_n^-(1324, 1423; 213)\big|_2^r$ and
  $|\mathcal{A}_n(1324, 1423; 213)\big|_2^n| = n - 2$.
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_1324_1423_213`:
  $a_n(1324, 1423; 213) = a_n(1324, 1342; 312) = \binom{n}{3} + 1$ for all $n \ge 3$.
- `Papers.arxiv_2505_02045.cyclicAvoidsCount_1324_1423_213_six`:
  concrete non-degenerate witness at $n = 6$ verifying `cyclicAvoidsSlicePlus 6 4`,
  `cyclicAvoidsSliceMinus 6 5`, and $a_6(1324, 1423; 213) = 21$.

## Source correspondence

- Lemma `\label{pan4-4}`: `card_cyclicAvoidsSlice_1324_1423_two`.
- Lemma `\label{pan4-5}`: `card_cyclicAvoidsSliceMinus_top`.
- Lemma `\label{pan4-6}`: `card_cyclicAvoidsSliceMinus_lt`.
- Lemma `\label{pan4-7}`: `card_cyclicAvoidsSlice_1324_1423_top`.
- Theorem `\label{pan4-8}`: `cyclicAvoidsCount_1324_1423_213`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_02045

section Section4b

private lemma inv_perm1423_eq_perm1342 : PatternPerm.perm1423.inv = perm1342 := by decide

private def sliceTwoSub (n r : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 2).filter fun π ↦
    ∃ (_ : 3 ≤ r) (_ : r ≤ n), (stdCyclePerm π ⟨r - 1, by omega⟩).val = n - 1

private lemma card_sliceTwoSub_top {n : ℕ} (hn3 : 3 ≤ n) :
    (sliceTwoSub n n).card = 1 := by
  have hsing : sliceTwoSub n n = {finRotate n} := by
    ext π
    rw [Finset.mem_singleton]
    simp only [sliceTwoSub, Finset.mem_filter]
    constructor
    · rintro ⟨hs, _, _, htop⟩
      rcases mem_cyclicAvoidsSlice.mp hs with ⟨hfin, _, _, _⟩
      rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, _, h213⟩
      have hmono := strictMonoOn_of_avoids_perm213_max (lo := 0) (hi := n - 1) (by omega) h213
        fun x _ hxn ↦ Fin.lt_def.mpr <| by
          rw [htop]
          have := (stdCyclePerm π x).isLt
          have hne : (stdCyclePerm π x).val ≠ n - 1 := fun h ↦ by
            have hv := congrArg Fin.val ((stdCyclePerm π).injective
              (Fin.ext (h.trans htop.symm)))
            dsimp at hv; omega
          omega
      have hstd : stdCyclePerm π = 1 := by
        ext i
        have hf_eq := strictMono_nat_eq_of_bounds (a := 0) (fun t ↦ (stdCyclePerm π t).val)
          (fun a b hab ↦ hmono a b (Nat.zero_le _) hab (by have := b.isLt; omega))
          (fun _ ↦ Nat.zero_le _)
          (fun t ↦ by simp) i
        simpa using hf_eq
      have hp := permOfStdCycle_stdCyclePerm hcyc
      rw [hstd, permOfStdCycle_def] at hp
      simpa using hp.symm
    · intro h; subst h
      have hstd1 : stdCyclePerm (finRotate n) = 1 := by
        have hp : permOfStdCycle (1 : Equiv.Perm (Fin n)) = finRotate n := by
          simp [permOfStdCycle_def]
        rw [← hp, stdCyclePerm_permOfStdCycle 1 (fun _ ↦ rfl)]
      have h213 : (stdCyclePerm (finRotate n)).AvoidsPattern PatternPerm.perm213 := by
        rw [hstd1, Equiv.Perm.avoidsPattern_perm213_iff]
        intro a b _ hab _ ⟨hba, _⟩
        change b < a at hba; exact not_lt_of_gt hab hba
      have h1324 : (finRotate n).AvoidsPattern perm1324 ∧
          (finRotate n).AvoidsPattern PatternPerm.perm1423 := by
        rw [avoidsPattern_perm1324_and_perm1423_iff]
        intro i j k l _ hjk hkl ⟨_, hkj, hkl'⟩
        by_cases hln : l.val + 1 = n
        · rw [finRotate_of_val_last hln] at hkl'
          exact Nat.not_lt_zero _ hkl'
        · have hl_lt : l.val + 1 < n := by have := l.isLt; omega
          have hk_lt : k.val + 1 < n := by have : k.val < l.val := hkl; omega
          have hj_lt : j.val + 1 < n := by have : j.val < k.val := hjk; omega
          rw [finRotate_of_val_lt hk_lt, finRotate_of_val_lt hj_lt] at hkj
          have h1 : k.val + 1 < j.val + 1 := hkj
          have : j.val < k.val := hjk; omega
      refine ⟨(mem_cyclicAvoidsSlice_of_bounds (by omega) (by omega)).mpr
        ⟨mem_cyclicAvoidsFinset.mpr ⟨isCyclicPerm_finRotate n, fun σ hσ ↦ ?_, h213⟩,
          by rw [hstd1]; rfl⟩, hn3, le_rfl, by rw [hstd1]; rfl⟩
      rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
      · rw [hσ1]; exact h1324.1
      · rw [Finset.mem_singleton.mp hσ2]; exact h1324.2
  rw [hsing, Finset.card_singleton]

private def canonPenultFun (n v : ℕ) (hn4 : 4 ≤ n) (_hv2 : 2 ≤ v) (hvn : v ≤ n - 2)
    (i : Fin n) : Fin n :=
  if i.val < v then ⟨i.val, i.isLt⟩
  else if h2 : i.val < n - 2 then ⟨i.val + 1, by omega⟩
  else if i.val = n - 2 then ⟨n - 1, by omega⟩
  else ⟨v, by omega⟩

private lemma canonPenultFun_inj (n v : ℕ) (hn4 : 4 ≤ n) (hv2 : 2 ≤ v) (hvn : v ≤ n - 2) :
    Function.Injective (canonPenultFun n v hn4 hv2 hvn) := by
  intro a b hab
  have hv := congrArg Fin.val hab; dsimp [canonPenultFun] at hv
  have := a.isLt; have := b.isLt
  split_ifs at hv <;> try dsimp at hv
  all_goals exact Fin.ext (by omega)

private def canonPenultPerm (n v : ℕ) (hn4 : 4 ≤ n) (hv2 : 2 ≤ v) (hvn : v ≤ n - 2) :
    Equiv.Perm (Fin n) :=
  permOfStdCycle (permOfInj (canonPenultFun n v hn4 hv2 hvn)
    (canonPenultFun_inj n v hn4 hv2 hvn))

private lemma val_stdCyclePerm_canonPenultPerm (n v : ℕ) (hn4 : 4 ≤ n) (hv2 : 2 ≤ v)
    (hvn : v ≤ n - 2) (i : Fin n) :
    (stdCyclePerm (canonPenultPerm n v hn4 hv2 hvn) i).val =
      if i.val < v then i.val
      else if i.val < n - 2 then i.val + 1
      else if i.val = n - 2 then n - 1
      else v := by
  unfold canonPenultPerm
  rw [stdCyclePerm_permOfStdCycle (permOfInj _ _)
    (fun hn ↦ by simp [canonPenultFun, show 0 < v by omega]), permOfInj_apply]
  dsimp [canonPenultFun]; split_ifs <;> rfl

private lemma card_sliceTwoSub_penult {n : ℕ} (hn4 : 4 ≤ n) :
    (sliceTwoSub n (n - 1)).card = n - 3 := by
  have hmem_canon : ∀ (v : ℕ) (hv2 : 2 ≤ v) (hvn : v ≤ n - 2),
      canonPenultPerm n v hn4 hv2 hvn ∈ sliceTwoSub n (n - 1) := by
    intro v hv2 hvn
    let π := canonPenultPerm n v hn4 hv2 hvn
    have hcyc : IsCyclicPerm π := isCyclicPerm_permOfStdCycle _
    have hstd := val_stdCyclePerm_canonPenultPerm n v hn4 hv2 hvn
    have h213 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm213 := by
      rw [Equiv.Perm.avoidsPattern_perm213_iff]
      intro a b c hab hbc ⟨hba, _⟩
      have hab' : a.val < b.val := hab
      have hbc' : b.val < c.val := hbc
      have := c.isLt
      have hba' : (stdCyclePerm π b).val < (stdCyclePerm π a).val := hba
      rw [hstd b, hstd a] at hba'
      split_ifs at hba' <;> omega
    have hval_π : ∀ x : Fin n,
        (π x).val =
          if x.val < v - 1 then x.val + 1
          else if x.val = v - 1 then v + 1
          else if x.val = v then 0
          else if x.val < n - 1 then x.val + 1
          else v := fun x ↦ by
      by_cases hxv1 : x.val < v - 1
      · rw [ite_eq_left hxv1]
        have hx_eq : stdCyclePerm π x = x := Fin.ext (by rw [hstd x, ite_eq_left (by omega)])
        have hlhs : π x = stdCyclePerm π ⟨x.val + 1, by omega⟩ := by
          conv_lhs => rw [← hx_eq]
          rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by omega)]
        rw [hlhs, hstd ⟨x.val + 1, by omega⟩, ite_eq_left (by dsimp; omega)]
      · rw [ite_eq_right hxv1]
        by_cases hxv_eq1 : x.val = v - 1
        · rw [ite_eq_left hxv_eq1]
          have hx_eq : stdCyclePerm π x = x := Fin.ext (by rw [hstd x, ite_eq_left (by omega)])
          have hlhs : π x = stdCyclePerm π ⟨x.val + 1, by omega⟩ := by
            conv_lhs => rw [← hx_eq]
            rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by omega)]
          rw [hlhs, hstd ⟨x.val + 1, by omega⟩, ite_eq_right (by dsimp; omega)]
          by_cases hvn2 : v < n - 2
          · rw [ite_eq_left (by dsimp; omega)]; dsimp; omega
          · rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]; omega
        · rw [ite_eq_right hxv_eq1]
          by_cases hxv : x.val = v
          · rw [ite_eq_left hxv]
            have hx_eq : stdCyclePerm π ⟨n - 1, by omega⟩ = x := Fin.ext (by
              rw [hstd ⟨n - 1, by omega⟩, ite_eq_right (by dsimp; omega),
                ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
              exact hxv.symm)
            have hlhs : π x = ⟨0, by omega⟩ := by
              conv_lhs => rw [← hx_eq]
              rw [apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
                stdCyclePerm_zero_apply]
            rw [hlhs]
          · rw [ite_eq_right hxv]
            by_cases hxn1 : x.val < n - 1
            · rw [ite_eq_left hxn1]
              have hk : stdCyclePerm π ⟨x.val - 1, by omega⟩ = x := Fin.ext (by
                rw [hstd ⟨x.val - 1, by omega⟩, ite_eq_right (by dsimp; omega),
                  ite_eq_left (by dsimp; omega)]; dsimp; omega)
              have hlhs : π x = stdCyclePerm π ⟨x.val - 1 + 1, by omega⟩ := by
                conv_lhs => rw [← hk]
                rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
              rw [hlhs, hstd ⟨x.val - 1 + 1, by omega⟩, ite_eq_right (by dsimp; omega)]
              by_cases hxn2 : x.val < n - 2
              · rw [ite_eq_left (by dsimp; omega)]; dsimp; omega
              · rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]; omega
            · rw [ite_eq_right hxn1]
              have hx_eq : stdCyclePerm π ⟨n - 2, by omega⟩ = x := Fin.ext (by
                rw [hstd ⟨n - 2, by omega⟩, ite_eq_right (by dsimp; omega),
                  ite_eq_right (by dsimp; omega), ite_eq_left rfl]
                have := x.isLt; omega)
              have hlhs : π x = stdCyclePerm π ⟨n - 2 + 1, by omega⟩ := by
                conv_lhs => rw [← hx_eq]
                rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
              rw [hlhs, hstd ⟨n - 2 + 1, by omega⟩, ite_eq_right (by dsimp; omega),
                ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
    have h1324 : π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423 := by
      rw [avoidsPattern_perm1324_and_perm1423_iff]
      intro i j k l hij hjk hkl ⟨hik, hkj, _⟩
      have hi' : i.val < j.val := hij
      have hj' : j.val < k.val := hjk
      have hk' : k.val < l.val := hkl
      have := l.isLt
      have h1 : (π i).val < (π k).val := hik
      have h2 : (π k).val < (π j).val := hkj
      rw [hval_π i, hval_π k] at h1
      rw [hval_π k, hval_π j] at h2
      split_ifs at h1 h2 <;> omega
    simp only [sliceTwoSub, Finset.mem_filter]
    refine ⟨(mem_cyclicAvoidsSlice_of_bounds le_rfl (by omega)).mpr
      ⟨mem_cyclicAvoidsFinset.mpr ⟨hcyc, fun σ hσ ↦ ?_, h213⟩,
        by rw [hstd ⟨1, by omega⟩, ite_eq_left (by dsimp; omega)]⟩,
      by omega, by omega,
      by
        have heq : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hstd ⟨n - 2, by omega⟩, ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_left rfl]⟩
    rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
    · rw [hσ1]; exact h1324.1
    · rw [Finset.mem_singleton.mp hσ2]; exact h1324.2
  have heq_canon : ∀ π ∈ sliceTwoSub n (n - 1),
      ∃ (v : ℕ) (hv2 : 2 ≤ v) (hvn : v ≤ n - 2),
        (stdCyclePerm π ⟨n - 1, by omega⟩).val = v ∧ π = canonPenultPerm n v hn4 hv2 hvn := by
    intro π hπ
    simp only [sliceTwoSub, Finset.mem_filter] at hπ
    rcases hπ with ⟨hs, _, _, htop'⟩
    rcases mem_cyclicAvoidsSlice.mp hs with ⟨hfin, _, _, hc1⟩
    rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, _, h213⟩
    have htop : (stdCyclePerm π ⟨n - 2, by omega⟩).val = n - 1 := by
      have heq : (⟨n - 2, by omega⟩ : Fin n) = ⟨n - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact htop'
    let v := (stdCyclePerm π ⟨n - 1, by omega⟩).val
    have hv2 : 2 ≤ v := by
      have hv0 : v ≠ 0 := fun h0 ↦ by
        have := congrArg Fin.val ((stdCyclePerm π).injective
          (Fin.ext (h0.trans (congrArg Fin.val (stdCyclePerm_zero_apply (by omega) π)).symm)))
        dsimp at this; omega
      have hv1 : v ≠ 1 := fun h1 ↦ by
        have := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext (h1.trans hc1.symm)))
        dsimp at this; omega
      omega
    have hvn : v ≤ n - 2 := by
      have hv_lt := (stdCyclePerm π ⟨n - 1, by omega⟩).isLt
      have hv_ne : v ≠ n - 1 := fun h ↦ by
        have := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext (h.trans htop.symm)))
        dsimp at this; omega
      dsimp [v] at *; omega
    refine ⟨v, hv2, hvn, rfl, ?_⟩
    have hmono := strictMonoOn_of_avoids_perm213_max (lo := 0) (hi := n - 2) (by omega) h213
      fun x _ hxn ↦ Fin.lt_def.mpr <| by
        rw [htop]
        have := (stdCyclePerm π x).isLt
        have hne : (stdCyclePerm π x).val ≠ n - 1 := fun h ↦ by
          have hv := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext (h.trans htop.symm)))
          dsimp at hv; omega
        omega
    let g : Fin (n - 2) → ℕ := fun t ↦
      let val := (stdCyclePerm π ⟨t.val, by have := t.isLt; omega⟩).val
      if val < v then val else val - 1
    have hg_ne_v : ∀ t : Fin (n - 2),
        (stdCyclePerm π ⟨t.val, by have := t.isLt; omega⟩).val ≠ v := fun t heq ↦ by
      have hv_inj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext heq))
      dsimp at hv_inj; have := t.isLt; omega
    have hg_lt_top : ∀ t : Fin (n - 2),
        (stdCyclePerm π ⟨t.val, by have := t.isLt; omega⟩).val < n - 1 := fun t ↦ by
      have hlt := hmono ⟨t.val, by have := t.isLt; omega⟩ ⟨n - 2, by omega⟩ (Nat.zero_le _)
        (Fin.lt_def.mpr t.isLt) le_rfl
      change (stdCyclePerm π ⟨t.val, by have := t.isLt; omega⟩).val <
        (stdCyclePerm π ⟨n - 2, by omega⟩).val at hlt
      omega
    have hg_eq : ∀ t : Fin (n - 2), g t = t.val := fun t ↦ by
      simpa using strictMono_nat_eq_of_bounds (a := 0) g
        (fun a b hab ↦ by
          have hlt : (stdCyclePerm π ⟨a.val, by have := a.isLt; omega⟩).val <
              (stdCyclePerm π ⟨b.val, by have := b.isLt; omega⟩).val :=
            hmono _ _ (Nat.zero_le _) (Fin.lt_def.mpr hab) (by dsimp; have := b.isLt; omega)
          have := hg_ne_v a; have := hg_ne_v b
          dsimp [g]; split_ifs <;> omega)
        (fun _ ↦ Nat.zero_le _)
        (fun s ↦ by
          have := hg_lt_top s; have := hg_ne_v s
          dsimp [g]; split_ifs <;> omega) t
    have hstd_eq : stdCyclePerm π = stdCyclePerm (canonPenultPerm n v hn4 hv2 hvn) := by
      ext i
      rw [val_stdCyclePerm_canonPenultPerm]
      by_cases hi_lt : i.val < n - 2
      · have hgt := hg_eq ⟨i.val, hi_lt⟩
        have hnev := hg_ne_v ⟨i.val, hi_lt⟩
        change (if (stdCyclePerm π i).val < v then (stdCyclePerm π i).val
          else (stdCyclePerm π i).val - 1) = i.val at hgt
        change (stdCyclePerm π i).val ≠ v at hnev
        split_ifs at hgt ⊢ <;> omega
      · by_cases hi_pen : i.val = n - 2
        · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext hi_pen
          rw [hi_eq, htop]; split_ifs <;> dsimp at * <;> omega
        · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
          rw [hi_eq]; split_ifs <;> dsimp [v] at * <;> omega
    exact (permOfStdCycle_stdCyclePerm hcyc).symm.trans
      (congrArg permOfStdCycle hstd_eq |>.trans
        (permOfStdCycle_stdCyclePerm (isCyclicPerm_permOfStdCycle _)))
  have hcard_bij : (sliceTwoSub n (n - 1)).card = (Finset.Icc 2 (n - 2)).card := by
    refine Finset.card_bij (fun π _ ↦ (stdCyclePerm π ⟨n - 1, by omega⟩).val) ?_ ?_ ?_
    · intro π hπ
      rcases heq_canon π hπ with ⟨v, hv2, hvn, hval, _⟩
      rw [hval]; exact Finset.mem_Icc.mpr ⟨hv2, hvn⟩
    · intro π1 hπ1 π2 hπ2 heq_v
      rcases heq_canon π1 hπ1 with ⟨v1, hv1_2, hv1_n, hv1_eq, hπ1_eq⟩
      rcases heq_canon π2 hπ2 with ⟨v2, hv2_2, hv2_n, hv2_eq, hπ2_eq⟩
      have hv12 : v1 = v2 := hv1_eq.symm.trans (heq_v.trans hv2_eq)
      subst hv12; exact hπ1_eq.trans hπ2_eq.symm
    · intro v hv
      rcases Finset.mem_Icc.mp hv with ⟨hv2, hvn⟩
      refine ⟨canonPenultPerm n v hn4 hv2 hvn, hmem_canon v hv2 hvn, ?_⟩
      rw [val_stdCyclePerm_canonPenultPerm, ite_eq_right (by dsimp; omega),
        ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
  rw [hcard_bij, Nat.card_Icc]; omega

private def canonMidFun (n r : ℕ) (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val < r - 1 then ⟨i.val, i.isLt⟩
  else if i.val = r - 1 then ⟨n - 1, by omega⟩
  else if (i.val - r) % 2 = 0 then ⟨r - 1 + (i.val - r) / 2, by have := i.isLt; omega⟩
  else ⟨n - 2 - (i.val - r) / 2, by omega⟩

private lemma canonMidFun_inj (n r : ℕ) (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n) :
    Function.Injective (canonMidFun n r hr3 hrn) := by
  intro a b hab
  have hv := congrArg Fin.val hab; dsimp [canonMidFun] at hv
  have := a.isLt; have := b.isLt
  split_ifs at hv <;> try dsimp at hv
  all_goals exact Fin.ext (by omega)

private def canonMidPerm (n r : ℕ) (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n) : Equiv.Perm (Fin n) :=
  permOfStdCycle (permOfInj (canonMidFun n r hr3 hrn) (canonMidFun_inj n r hr3 hrn))

private lemma val_stdCyclePerm_canonMidPerm (n r : ℕ) (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n)
    (i : Fin n) :
    (stdCyclePerm (canonMidPerm n r hr3 hrn) i).val =
      if i.val < r - 1 then i.val
      else if i.val = r - 1 then n - 1
      else if (i.val - r) % 2 = 0 then r - 1 + (i.val - r) / 2
      else n - 2 - (i.val - r) / 2 := by
  unfold canonMidPerm
  rw [stdCyclePerm_permOfStdCycle (permOfInj _ _)
    (fun hn ↦ by simp [canonMidFun, show 0 < r - 1 by omega]), permOfInj_apply]
  dsimp [canonMidFun]; split_ifs <;> rfl

private lemma card_sliceTwoSub_mid_aux1 {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hcyc : IsCyclicPerm π)
    (hc1 : (stdCyclePerm π ⟨1, by omega⟩).val = 1)
    (hcr : (stdCyclePerm π ⟨r - 1, by omega⟩).val = n - 1)
    (h213 : (stdCyclePerm π).AvoidsPattern PatternPerm.perm213)
    (h1324 : π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423) :
    ∀ (k : ℕ) (hk : k < r - 1), (stdCyclePerm π ⟨k, by omega⟩).val = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkr
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1; exact hc1
      · have hk2 : 2 ≤ k := by omega
        by_contra hne
        obtain ⟨q, hq⟩ := (stdCyclePerm π).surjective ⟨k, by omega⟩
        have hq_val : (stdCyclePerm π q).val = k := congrArg Fin.val hq
        have hq_gt_k : k < q.val := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
          · have hq_eq : q = ⟨k, by omega⟩ := Fin.ext heq
            rw [hq_eq] at hq_val; exact hne hq_val
          · have := ih q.val hlt (by omega)
            have hq_val' : (stdCyclePerm π ⟨q.val, by omega⟩).val = k := hq_val
            omega
        have hnot_lt_k : ∀ x : Fin n, k ≤ x.val → x ≠ q → k < (stdCyclePerm π x).val := by
          intro x hkx hxq
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
          · exact hxq ((stdCyclePerm π).injective (Fin.ext (heq.trans hq_val.symm)))
          · have hp := ih (stdCyclePerm π x).val hlt (by omega)
            have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext hp.symm))
            dsimp at hinj; omega
        have hck_gt : k < (stdCyclePerm π ⟨k, by omega⟩).val :=
          hnot_lt_k ⟨k, by omega⟩ le_rfl (fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega)
        have hq_ge_r : r ≤ q.val := by
          by_contra hlt_r
          rcases eq_or_lt_of_le (show q.val ≤ r - 1 by omega) with heq_r1 | hlt_r1
          · have hq_eq : q = ⟨r - 1, by omega⟩ := Fin.ext heq_r1
            rw [hq_eq, hcr] at hq_val; omega
          · have hck_lt : (stdCyclePerm π ⟨k, by omega⟩).val < n - 1 := by
              have := (stdCyclePerm π ⟨k, by omega⟩).isLt
              have hne_top : (stdCyclePerm π ⟨k, by omega⟩).val ≠ n - 1 := fun h ↦ by
                have hinj := congrArg Fin.val ((stdCyclePerm π).injective
                  (Fin.ext (h.trans hcr.symm)))
                dsimp at hinj; omega
              omega
            exact (Equiv.Perm.avoidsPattern_perm213_iff (stdCyclePerm π)).mp h213
              ⟨k, by omega⟩ q ⟨r - 1, by omega⟩
              (Fin.lt_def.mpr hq_gt_k) (Fin.lt_def.mpr hlt_r1)
              ⟨Fin.lt_def.mpr (by rw [hq_val]; exact hck_gt),
               Fin.lt_def.mpr (by rw [hcr]; exact hck_lt)⟩
        rcases eq_or_lt_of_le hq_ge_r with hqr_eq | hqr_gt
        · have hcr_val : (stdCyclePerm π ⟨r, by omega⟩).val = k := by
            have hq_eq : q = ⟨r, by omega⟩ := Fin.ext hqr_eq.symm
            rw [← hq_eq]; exact hq_val
          have hpart : ∀ (p q' : Fin n),
              k ≤ p.val → p.val < r - 1 → r < q'.val → stdCyclePerm π q' < stdCyclePerm π p := by
            intro p q' hkp hpr hrq'
            have hp_gt : k < (stdCyclePerm π p).val :=
              hnot_lt_k p hkp (fun h ↦ by have := congrArg Fin.val h; omega)
            have hnot := (Equiv.Perm.avoidsPattern_perm213_iff (stdCyclePerm π)).mp h213
              p ⟨r, by omega⟩ q' (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hrq')
            exact lt_of_le_of_ne
              (le_of_not_gt fun hpq' ↦ hnot ⟨Fin.lt_def.mpr (by rw [hcr_val]; exact hp_gt), hpq'⟩)
              fun heq ↦ by
                have hinj := congrArg Fin.val ((stdCyclePerm π).injective heq); omega
          let i1 : Fin n := ⟨k - 2, by omega⟩
          let i2 : Fin n := ⟨k - 1, by omega⟩
          let i3 : Fin n := ⟨k, by omega⟩
          let i4 : Fin n := stdCyclePerm π ⟨r - 2, by omega⟩
          have hπ_i1 : (π i1).val = k - 1 := by
            have h1 : stdCyclePerm π ⟨k - 2, by omega⟩ = i1 :=
              Fin.ext (ih (k - 2) (by omega) (by omega))
            rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            have heq : (⟨(⟨k - 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
                ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]
            exact ih (k - 1) (by omega) (by omega)
          have hπ_i2 : (π i2).val = (stdCyclePerm π ⟨k, by omega⟩).val := by
            have h1 : stdCyclePerm π ⟨k - 1, by omega⟩ = i2 :=
              Fin.ext (ih (k - 1) (by omega) (by omega))
            rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            exact congrArg (fun x ↦ (stdCyclePerm π x).val) (Fin.ext (by dsimp; omega))
          have hπ_i3 : (π i3).val = (stdCyclePerm π ⟨r + 1, by omega⟩).val := by
            have h1 : stdCyclePerm π ⟨r, by omega⟩ = i3 := Fin.ext hcr_val
            rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have hcr1_gt : k < (stdCyclePerm π ⟨r + 1, by omega⟩).val :=
            hnot_lt_k ⟨r + 1, by omega⟩ (by dsimp; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          have hcr1_lt_ck :
              (stdCyclePerm π ⟨r + 1, by omega⟩).val < (stdCyclePerm π ⟨k, by omega⟩).val :=
            hpart ⟨k, by omega⟩ ⟨r + 1, by omega⟩ le_rfl hkr (by dsimp; omega)
          have hi4_gt_k : k < i4.val :=
            hnot_lt_k ⟨r - 2, by omega⟩ (by dsimp; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          have hπ_i4 : (π i4).val = n - 1 := by
            dsimp [i4]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            have heq : (⟨r - 2 + 1, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq, hcr]
          have hcr1_lt_top : (stdCyclePerm π ⟨r + 1, by omega⟩).val < n - 1 := by
            have := (stdCyclePerm π ⟨r + 1, by omega⟩).isLt
            have hne_top : (stdCyclePerm π ⟨r + 1, by omega⟩).val ≠ n - 1 := fun h ↦ by
              have hv := congrArg Fin.val ((stdCyclePerm π).injective
                (Fin.ext (h.trans hcr.symm)))
              dsimp at hv; omega
            omega
          exact (avoidsPattern_perm1324_and_perm1423_iff π).mp h1324 i1 i2 i3 i4
            (Fin.lt_def.mpr (by dsimp [i1, i2]; omega))
            (Fin.lt_def.mpr (by dsimp [i2, i3]; omega))
            (Fin.lt_def.mpr (by dsimp [i3]; exact hi4_gt_k))
            ⟨Fin.lt_def.mpr (by rw [hπ_i1, hπ_i3]; omega),
             Fin.lt_def.mpr (by rw [hπ_i3, hπ_i2]; exact hcr1_lt_ck),
             Fin.lt_def.mpr (by rw [hπ_i3, hπ_i4]; exact hcr1_lt_top)⟩
        · let i1 : Fin n := ⟨k - 2, by omega⟩
          let i2 : Fin n := ⟨k - 1, by omega⟩
          let i3 : Fin n := stdCyclePerm π ⟨q.val - 1, by have := q.isLt; omega⟩
          let i4 : Fin n := ⟨n - 1, by omega⟩
          have hπ_i1 : (π i1).val = k - 1 := by
            have h1 : stdCyclePerm π ⟨k - 2, by omega⟩ = i1 :=
              Fin.ext (ih (k - 2) (by omega) (by omega))
            rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            have heq : (⟨(⟨k - 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
                ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq]
            exact ih (k - 1) (by omega) (by omega)
          have hπ_i2 : k < (π i2).val := by
            have h1 : stdCyclePerm π ⟨k - 1, by omega⟩ = i2 :=
              Fin.ext (ih (k - 1) (by omega) (by omega))
            rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            have heq : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]; exact hck_gt
          have hi3_gt_k : k < i3.val :=
            hnot_lt_k ⟨q.val - 1, by have := q.isLt; omega⟩ (by dsimp; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          have hi3_lt_top : i3.val < n - 1 := by
            have := i3.isLt
            have hne_top : i3.val ≠ n - 1 := fun h ↦ by
              have hinj := congrArg Fin.val ((stdCyclePerm π).injective
                (Fin.ext (h.trans hcr.symm)))
              dsimp at hinj; omega
            omega
          have hπ_i3 : (π i3).val = k := by
            dsimp [i3]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            have heq : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin n) = q :=
              Fin.ext (by dsimp; omega)
            rw [heq, hq_val]
          have hπ_i4_gt : k < (π i4).val := by
            have h1 : stdCyclePerm π ⟨r - 1, by omega⟩ = i4 := Fin.ext hcr
            rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
            have heq : (⟨r - 1 + 1, by omega⟩ : Fin n) = ⟨r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]
            exact hnot_lt_k ⟨r, by omega⟩ (by dsimp; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          exact (avoidsPattern_perm1324_and_perm1423_iff π).mp h1324 i1 i2 i3 i4
            (Fin.lt_def.mpr (by dsimp [i1, i2]; omega))
            (Fin.lt_def.mpr (by dsimp [i2]; omega))
            (Fin.lt_def.mpr hi3_lt_top)
            ⟨Fin.lt_def.mpr (by rw [hπ_i1, hπ_i3]; omega),
             Fin.lt_def.mpr (by rw [hπ_i3]; exact hπ_i2),
             Fin.lt_def.mpr (by rw [hπ_i3]; exact hπ_i4_gt)⟩

private lemma card_sliceTwoSub_mid_aux2 {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n)
    {π : Equiv.Perm (Fin n)} (hcyc : IsCyclicPerm π)
    (hc1 : (stdCyclePerm π ⟨1, by omega⟩).val = 1)
    (hcr : (stdCyclePerm π ⟨r - 1, by omega⟩).val = n - 1)
    (h1324 : π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423)
    (hprefix : ∀ (k : ℕ) (hk : k < r - 1), (stdCyclePerm π ⟨k, by omega⟩).val = k) :
    ∀ (t : ℕ) (hrt : r + t < n),
      (stdCyclePerm π ⟨r + t, hrt⟩).val =
        if t % 2 = 0 then r - 1 + t / 2 else n - 2 - t / 2 := by
  have hanti_tail : ∀ x y : Fin n, r - 1 ≤ x.val → x < y → (π x).val ≠ 0 → π y < π x := by
    intro x y hxr hxy hnx0
    by_contra hle
    have hlt_xy : π x < π y :=
      lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ hxy.ne (π.injective heq)
    have h0_val : (π ⟨0, by omega⟩).val = 1 := by
      rw [← stdCyclePerm_one_apply hcyc (by omega), hc1]
    have hr2_val : (π ⟨r - 2, by omega⟩).val = n - 1 := by
      have h1 : stdCyclePerm π ⟨r - 2, by omega⟩ = ⟨r - 2, by omega⟩ :=
        Fin.ext (hprefix (r - 2) (by omega))
      rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
      have heq : (⟨r - 2 + 1, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hcr]
    have hpx_ge2 : 2 ≤ (π x).val := by
      have hne1 : (π x).val ≠ 1 := fun hv1 ↦ by
        have := congrArg Fin.val (π.injective (Fin.ext (hv1.trans h0_val.symm)))
        dsimp at this; omega
      omega
    have hpx_lt_top : (π x).val < n - 1 := by
      have := (π x).isLt
      have hne_top : (π x).val ≠ n - 1 := fun hv_top ↦ by
        have := congrArg Fin.val (π.injective (Fin.ext (hv_top.trans hr2_val.symm)))
        dsimp at this; omega
      omega
    exact (avoidsPattern_perm1324_and_perm1423_iff π).mp h1324 ⟨0, by omega⟩ ⟨r - 2, by omega⟩ x y
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hxy
      ⟨Fin.lt_def.mpr (by rw [h0_val]; omega), Fin.lt_def.mpr (by rw [hr2_val]; exact hpx_lt_top),
       hlt_xy⟩
  have hsuffix_bounds : ∀ (k : Fin n), r ≤ k.val →
      r - 1 ≤ (stdCyclePerm π k).val ∧ (stdCyclePerm π k).val ≤ n - 2 := fun k hkr ↦ by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h_ih := hprefix (stdCyclePerm π k).val (by omega)
      have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext h_ih.symm))
      dsimp at hinj; omega
    · have := (stdCyclePerm π k).isLt
      have hne_top : (stdCyclePerm π k).val ≠ n - 1 := fun h ↦ by
        have hinj := congrArg Fin.val ((stdCyclePerm π).injective (Fin.ext (h.trans hcr.symm)))
        dsimp at hinj; omega
      omega
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro hrt
    have hexists_gt : ∀ (target : ℕ), r - 1 ≤ target → target ≤ n - 2 →
        (stdCyclePerm π ⟨r + t, hrt⟩).val ≠ target →
        (∀ u : ℕ, u < t →
          (if u % 2 = 0 then r - 1 + u / 2 else n - 2 - u / 2) ≠ target) →
        ∃ q : Fin n, r + t < q.val ∧ (stdCyclePerm π q).val = target := by
      intro target ht_lo ht_hi hne_cur hne_prev
      obtain ⟨q, hq⟩ := (stdCyclePerm π).surjective ⟨target, by omega⟩
      have hq_val : (stdCyclePerm π q).val = target := congrArg Fin.val hq
      refine ⟨q, ?_, hq_val⟩
      by_contra hle
      rcases lt_or_ge q.val (r - 1) with hlt1 | hge1
      · have hp_ih := hprefix q.val hlt1
        have hq_eq : (⟨q.val, by omega⟩ : Fin n) = q := rfl
        rw [hq_eq] at hp_ih; omega
      · rcases eq_or_lt_of_le hge1 with heq_r1 | hgt_r1
        · have hq_eq : q = ⟨r - 1, by omega⟩ := Fin.ext heq_r1.symm
          rw [hq_eq, hcr] at hq_val; omega
        · let u := q.val - r
          rcases eq_or_lt_of_le (show u ≤ t by dsimp [u]; omega) with hut | hu_lt
          · have hq_eq : q = ⟨r + t, hrt⟩ := Fin.ext (by dsimp [u] at hut ⊢; omega)
            rw [hq_eq] at hq_val; exact hne_cur hq_val
          · have hqu_lt : r + u < n := by dsimp [u]; omega
            have h_ih := ih u hu_lt hqu_lt
            have hq_eq : q = ⟨r + u, hqu_lt⟩ := Fin.ext (by dsimp [u]; omega)
            rw [← hq_eq, hq_val] at h_ih
            exact hne_prev u hu_lt h_ih.symm
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, add_zero]
      have hπ_top : π ⟨n - 1, by omega⟩ = stdCyclePerm π ⟨r, hrt⟩ := by
        have h1 : stdCyclePerm π ⟨r - 1, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hcr
        rw [← h1, apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        exact congrArg (stdCyclePerm π) (Fin.ext (by dsimp; omega))
      have hge := (hsuffix_bounds ⟨r, hrt⟩ le_rfl).1
      by_contra hne
      obtain ⟨q, hq_gt, hq_val⟩ := hexists_gt (r - 1) le_rfl (by omega) hne
        (fun u hu ↦ by omega)
      let prev := stdCyclePerm π ⟨q.val - 1, by have := q.isLt; omega⟩
      have hprev_bounds := hsuffix_bounds ⟨q.val - 1, by have := q.isLt; omega⟩ (by dsimp; omega)
      have hπ_prev : (π prev).val = r - 1 := by
        dsimp [prev]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        have heq : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin n) = q :=
          Fin.ext (by dsimp; omega)
        rw [heq, hq_val]
      have hlt_anti := hanti_tail prev ⟨n - 1, by omega⟩ hprev_bounds.1
        (Fin.lt_def.mpr (by dsimp; omega)) (by rw [hπ_prev]; omega)
      have hlt_v : (π ⟨n - 1, by omega⟩).val < (π prev).val := hlt_anti
      rw [hπ_top, hπ_prev] at hlt_v; omega
    · have ht1_lt : r + (t - 1) < n := by omega
      have hprev_eq := ih (t - 1) (by omega) ht1_lt
      let prev : Fin n := stdCyclePerm π ⟨r + (t - 1), ht1_lt⟩
      have hπ_prev : π prev = stdCyclePerm π ⟨r + t, hrt⟩ := by
        dsimp [prev]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
        exact congrArg (stdCyclePerm π) (Fin.ext (by dsimp; omega))
      have h_rem_bounds : ∀ u : ℕ, (hu : r + u < n) → t ≤ u →
          r - 1 + (t + 1) / 2 ≤ (stdCyclePerm π ⟨r + u, hu⟩).val ∧
            (stdCyclePerm π ⟨r + u, hu⟩).val ≤ n - 2 - t / 2 := by
        intro u hu htu
        have hsb := hsuffix_bounds ⟨r + u, hu⟩ (by dsimp; omega)
        refine ⟨?_, ?_⟩
        · by_contra hlt_lo
          let s := (stdCyclePerm π ⟨r + u, hu⟩).val - (r - 1)
          have hs_lt : 2 * s < t := by dsimp [s]; omega
          have h2s_lt : r + 2 * s < n := by omega
          have his := ih (2 * s) hs_lt h2s_lt
          have heven : (2 * s) % 2 = 0 := Nat.mul_mod_right 2 s
          have hdiv : (2 * s) / 2 = s := by omega
          rw [ite_eq_left heven, hdiv] at his
          have heq_v : (stdCyclePerm π ⟨r + 2 * s, h2s_lt⟩).val =
              (stdCyclePerm π ⟨r + u, hu⟩).val := by dsimp [s] at his ⊢; omega
          have heq_idx : (⟨r + 2 * s, h2s_lt⟩ : Fin n) = ⟨r + u, hu⟩ :=
            (stdCyclePerm π).injective (Fin.ext heq_v)
          have hinj := congrArg Fin.val heq_idx
          dsimp at hinj; omega
        · by_contra hgt_hi
          let s := n - 2 - (stdCyclePerm π ⟨r + u, hu⟩).val
          have hs_lt : 2 * s + 1 < t := by dsimp [s]; omega
          have h2s1_lt : r + (2 * s + 1) < n := by omega
          have his := ih (2 * s + 1) hs_lt h2s1_lt
          have hodd : (2 * s + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * s + 1) / 2 = s := by omega
          rw [ite_eq_right hodd, hdiv] at his
          have heq_v : (stdCyclePerm π ⟨r + (2 * s + 1), h2s1_lt⟩).val =
              (stdCyclePerm π ⟨r + u, hu⟩).val := by dsimp [s] at his ⊢; omega
          have heq_idx : (⟨r + (2 * s + 1), h2s1_lt⟩ : Fin n) = ⟨r + u, hu⟩ :=
            (stdCyclePerm π).injective (Fin.ext heq_v)
          have hinj := congrArg Fin.val heq_idx
          dsimp at hinj; omega
      have hcur_bounds := h_rem_bounds t hrt le_rfl
      by_cases hteven : t % 2 = 0
      · rw [ite_eq_left hteven]
        rw [ite_eq_right (by omega)] at hprev_eq
        have hprev_val : prev.val = n - 2 - (t - 1) / 2 := hprev_eq
        have hge_lo : r - 1 + t / 2 ≤ (stdCyclePerm π ⟨r + t, hrt⟩).val := by
          have : (t + 1) / 2 = t / 2 := by omega
          omega
        by_contra hne
        obtain ⟨q, hq_gt, hq_val⟩ := hexists_gt (r - 1 + t / 2) (by omega) (by omega) hne
          (fun u hu ↦ by split_ifs <;> omega)
        let prev_q := stdCyclePerm π ⟨q.val - 1, by have := q.isLt; omega⟩
        have hqu_lt : r + (q.val - 1 - r) < n := by have := q.isLt; omega
        have hprev_q_bounds := h_rem_bounds (q.val - 1 - r) hqu_lt (by omega)
        have hprev_q_eq : (⟨r + (q.val - 1 - r), hqu_lt⟩ : Fin n) =
            ⟨q.val - 1, by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hprev_q_eq] at hprev_q_bounds
        have hπ_prev_q : (π prev_q).val = r - 1 + t / 2 := by
          dsimp [prev_q]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin n) = q :=
            Fin.ext (by dsimp; omega)
          rw [heq, hq_val]
        have hp_lt_prev : prev_q < prev := Fin.lt_def.mpr (by
          have hne_pq : prev_q ≠ prev := fun h ↦ by
            have hinj := congrArg Fin.val ((stdCyclePerm π).injective h)
            dsimp at hinj; omega
          have hne_v : prev_q.val ≠ prev.val := fun h ↦ hne_pq (Fin.ext h)
          have : t / 2 = (t - 1) / 2 + 1 := by omega
          dsimp [prev_q] at hprev_q_bounds hne_v ⊢; omega)
        have hlt_v : (π prev).val < (π prev_q).val :=
          hanti_tail prev_q prev (by dsimp [prev_q]; omega) hp_lt_prev (by rw [hπ_prev_q]; omega)
        rw [hπ_prev, hπ_prev_q] at hlt_v; omega
      · rw [ite_eq_right hteven]
        rw [ite_eq_left (by omega)] at hprev_eq
        have hprev_val : prev.val = r - 1 + (t - 1) / 2 := hprev_eq
        have hle_hi : (stdCyclePerm π ⟨r + t, hrt⟩).val ≤ n - 2 - t / 2 := hcur_bounds.2
        by_contra hne
        obtain ⟨q, hq_gt, hq_val⟩ := hexists_gt (n - 2 - t / 2) (by omega) (by omega) hne
          (fun u hu ↦ by split_ifs <;> omega)
        let prev_q := stdCyclePerm π ⟨q.val - 1, by have := q.isLt; omega⟩
        have hqu_lt : r + (q.val - 1 - r) < n := by have := q.isLt; omega
        have hprev_q_bounds := h_rem_bounds (q.val - 1 - r) hqu_lt (by omega)
        have hprev_q_eq : (⟨r + (q.val - 1 - r), hqu_lt⟩ : Fin n) =
            ⟨q.val - 1, by have := q.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hprev_q_eq] at hprev_q_bounds
        have hπ_prev_q : (π prev_q).val = n - 2 - t / 2 := by
          dsimp [prev_q]; rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          have heq : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin n) = q :=
            Fin.ext (by dsimp; omega)
          rw [heq, hq_val]
        have hprev_lt_pq : prev < prev_q := Fin.lt_def.mpr (by
          have hne_pq : prev ≠ prev_q := fun h ↦ by
            have hinj := congrArg Fin.val ((stdCyclePerm π).injective h)
            dsimp at hinj; omega
          have hne_v : prev.val ≠ prev_q.val := fun h ↦ hne_pq (Fin.ext h)
          have : (t - 1) / 2 = t / 2 := by omega
          have : (t + 1) / 2 = t / 2 + 1 := by omega
          dsimp [prev_q] at hprev_q_bounds hne_v ⊢; omega)
        have hlt_v : (π prev_q).val < (π prev).val :=
          hanti_tail prev prev_q (by omega) hprev_lt_pq (by rw [hπ_prev]; omega)
        rw [hπ_prev, hπ_prev_q] at hlt_v; omega

private lemma mem_canonMidPerm_sliceTwoSub {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n) :
    canonMidPerm n r hr3 hrn ∈ sliceTwoSub n r := by
  let π0 := canonMidPerm n r hr3 hrn
  have hcyc : IsCyclicPerm π0 := isCyclicPerm_permOfStdCycle _
  have hstd := val_stdCyclePerm_canonMidPerm n r hr3 hrn
  have h213 : (stdCyclePerm π0).AvoidsPattern PatternPerm.perm213 := by
    rw [Equiv.Perm.avoidsPattern_perm213_iff]
    intro a b c hab hbc ⟨hba, hac⟩
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have := c.isLt
    have h1 : (stdCyclePerm π0 b).val < (stdCyclePerm π0 a).val := hba
    have h2 : (stdCyclePerm π0 a).val < (stdCyclePerm π0 c).val := hac
    rw [hstd b, hstd a] at h1
    rw [hstd a, hstd c] at h2
    split_ifs at h1 h2 <;> omega
  let x0 := r - 1 + (n - r) / 2
  have hval_π0 : ∀ x : Fin n,
      (π0 x).val =
        if x.val < r - 2 then x.val + 1
        else if x.val = r - 2 then n - 1
        else if x.val < x0 then n + r - 3 - x.val
        else if x.val = x0 then 0
        else n + r - 2 - x.val := fun x ↦ by
    by_cases hxr2 : x.val < r - 2
    · rw [ite_eq_left hxr2]
      have hx_eq : stdCyclePerm π0 x = x := Fin.ext (by rw [hstd x, ite_eq_left (by omega)])
      have hlhs : π0 x = stdCyclePerm π0 ⟨x.val + 1, by omega⟩ := by
        conv_lhs => rw [← hx_eq]
        rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by omega)]
      rw [hlhs, hstd ⟨x.val + 1, by omega⟩, ite_eq_left (by dsimp; omega)]
    · rw [ite_eq_right hxr2]
      by_cases hxr_eq2 : x.val = r - 2
      · rw [ite_eq_left hxr_eq2]
        have hx_eq : stdCyclePerm π0 x = x := Fin.ext (by rw [hstd x, ite_eq_left (by omega)])
        have hlhs : π0 x = stdCyclePerm π0 ⟨x.val + 1, by omega⟩ := by
          conv_lhs => rw [← hx_eq]
          rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by omega)]
        rw [hlhs, hstd ⟨x.val + 1, by omega⟩, ite_eq_right (by dsimp; omega),
          ite_eq_left (by dsimp; omega)]
      · rw [ite_eq_right hxr_eq2]
        by_cases hxx0 : x.val < x0
        · rw [ite_eq_left hxx0]
          let s := x.val - (r - 1)
          have hidx_lt : r + 2 * s < n := by dsimp [s, x0] at *; omega
          have hidx_succ : r + 2 * s + 1 < n := by dsimp [s, x0] at *; omega
          have hx_eq : stdCyclePerm π0 ⟨r + 2 * s, hidx_lt⟩ = x := Fin.ext (by
            rw [hstd ⟨r + 2 * s, hidx_lt⟩]
            dsimp only
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            dsimp [s]; omega)
          have hlhs : π0 x = stdCyclePerm π0 ⟨r + 2 * s + 1, hidx_succ⟩ := by
            conv_lhs => rw [← hx_eq]
            rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
          rw [hlhs, hstd ⟨r + 2 * s + 1, hidx_succ⟩]
          dsimp only
          have h1 : (r + 2 * s + 1 - r) % 2 ≠ 0 := by omega
          have h2 : (r + 2 * s + 1 - r) / 2 = s := by omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, h2]
          dsimp [s]; omega
        · rw [ite_eq_right hxx0]
          by_cases hx_eq_x0 : x.val = x0
          · rw [ite_eq_left hx_eq_x0]
            have hx_eq : stdCyclePerm π0 ⟨n - 1, by omega⟩ = x := Fin.ext (by
              rw [hstd ⟨n - 1, by omega⟩]
              dsimp only
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              dsimp [x0] at hx_eq_x0 ⊢; split_ifs <;> omega)
            have hlhs : π0 x = ⟨0, by omega⟩ := by
              conv_lhs => rw [← hx_eq]
              rw [apply_stdCyclePerm hcyc, finRotate_of_val_last (by dsimp; omega),
                stdCyclePerm_zero_apply]
            rw [hlhs]
          · rw [ite_eq_right hx_eq_x0]
            by_cases hxn1 : x.val = n - 1
            · have hx_eq : stdCyclePerm π0 ⟨r - 1, by omega⟩ = x := Fin.ext (by
                rw [hstd ⟨r - 1, by omega⟩]
                dsimp only
                rw [ite_eq_right (by omega), ite_eq_left rfl]
                exact hxn1.symm)
              have hlhs : π0 x = stdCyclePerm π0 ⟨r - 1 + 1, by omega⟩ := by
                conv_lhs => rw [← hx_eq]
                rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
              rw [hlhs, hstd ⟨r - 1 + 1, by omega⟩]
              dsimp only
              have hr0_ev : (r - 1 + 1 - r) % 2 = 0 := by omega
              have hr0_div : (r - 1 + 1 - r) / 2 = 0 := by omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr0_ev, hr0_div]
              omega
            · have hx_lt : x.val < n - 1 := by have := x.isLt; omega
              let s := n - 2 - x.val
              have hidx_lt : r + (2 * s + 1) < n := by dsimp [s, x0] at *; omega
              have hidx_succ : r + (2 * s + 1) + 1 < n := by dsimp [s, x0] at *; omega
              have h1 : (r + (2 * s + 1) - r) % 2 ≠ 0 := by omega
              have h2 : (r + (2 * s + 1) - r) / 2 = s := by omega
              have hx_eq : stdCyclePerm π0 ⟨r + (2 * s + 1), hidx_lt⟩ = x := Fin.ext (by
                rw [hstd ⟨r + (2 * s + 1), hidx_lt⟩]
                dsimp only
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, h2]
                dsimp [s]; omega)
              have hlhs : π0 x = stdCyclePerm π0 ⟨r + (2 * s + 1) + 1, hidx_succ⟩ := by
                conv_lhs => rw [← hx_eq]
                rw [apply_stdCyclePerm hcyc, finRotate_of_val_lt (by dsimp; omega)]
              have h3 : (r + (2 * s + 1) + 1 - r) % 2 = 0 := by omega
              have h4 : (r + (2 * s + 1) + 1 - r) / 2 = s + 1 := by omega
              rw [hlhs, hstd ⟨r + (2 * s + 1) + 1, hidx_succ⟩]
              dsimp only
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3, h4]
              dsimp [s]; omega
  have h1324 : π0.AvoidsPattern perm1324 ∧ π0.AvoidsPattern PatternPerm.perm1423 := by
    rw [avoidsPattern_perm1324_and_perm1423_iff]
    intro i j k l hij hjk hkl ⟨hik, hkj, hkl'⟩
    have hi' : i.val < j.val := hij
    have hj' : j.val < k.val := hjk
    have hk' : k.val < l.val := hkl
    have := l.isLt
    have h1 : (π0 i).val < (π0 k).val := hik
    have h2 : (π0 k).val < (π0 j).val := hkj
    have h3 : (π0 k).val < (π0 l).val := hkl'
    by_cases hkr2 : k.val < r - 2
    · have hkj_eq : (π0 k).val = k.val + 1 := by rw [hval_π0 k, ite_eq_left hkr2]
      have hj_eq : (π0 j).val = j.val + 1 := by rw [hval_π0 j, ite_eq_left (by omega)]
      omega
    · by_cases hk_eq_r2 : k.val = r - 2
      · have hkk : (π0 k).val = n - 1 := by
          rw [hval_π0 k, ite_eq_right hkr2, ite_eq_left hk_eq_r2]
        have := (π0 l).isLt; omega
      · by_cases hkx0 : k.val < x0
        · have hkk : (π0 k).val = n + r - 3 - k.val := by
            rw [hval_π0 k, ite_eq_right hkr2, ite_eq_right hk_eq_r2, ite_eq_left hkx0]
          have hjj : (π0 j).val =
              if j.val < r - 2 then j.val + 1
              else if j.val = r - 2 then n - 1
              else n + r - 3 - j.val := by
            rw [hval_π0 j]; split_ifs <;> dsimp [x0] at * <;> omega
          have hll : (π0 l).val =
              if l.val < x0 then n + r - 3 - l.val
              else if l.val = x0 then 0
              else n + r - 2 - l.val := by
            rw [hval_π0 l, ite_eq_right (by omega : ¬ l.val < r - 2),
              ite_eq_right (by omega : l.val ≠ r - 2)]
          split_ifs at hjj hll <;> dsimp [x0] at * <;> omega
        · by_cases hkx_eq : k.val = x0
          · have hkk : (π0 k).val = 0 := by
              rw [hval_π0 k, ite_eq_right hkr2, ite_eq_right hk_eq_r2,
                ite_eq_right hkx0, ite_eq_left hkx_eq]
            omega
          · have hkk : (π0 k).val = n + r - 2 - k.val := by
              rw [hval_π0 k, ite_eq_right hkr2, ite_eq_right hk_eq_r2,
                ite_eq_right hkx0, ite_eq_right hkx_eq]
            have hll : (π0 l).val = n + r - 2 - l.val := by
              rw [hval_π0 l, ite_eq_right (by omega : ¬ l.val < r - 2),
                ite_eq_right (by omega : l.val ≠ r - 2),
                ite_eq_right (by omega : ¬ l.val < x0),
                ite_eq_right (by omega : l.val ≠ x0)]
            omega
  simp only [sliceTwoSub, Finset.mem_filter]
  refine ⟨(mem_cyclicAvoidsSlice_of_bounds le_rfl (by omega)).mpr
    ⟨mem_cyclicAvoidsFinset.mpr ⟨hcyc, fun σ hσ ↦ ?_, h213⟩,
      by rw [hstd ⟨1, by omega⟩, ite_eq_left (by dsimp; omega)]⟩,
    hr3, by omega,
    by rw [hstd ⟨r - 1, by omega⟩, ite_eq_right (by dsimp; omega), ite_eq_left rfl]⟩
  rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
  · rw [hσ1]; exact h1324.1
  · rw [Finset.mem_singleton.mp hσ2]; exact h1324.2

private lemma card_sliceTwoSub_mid {n r : ℕ} (hr3 : 3 ≤ r) (hrn : r + 2 ≤ n) :
    (sliceTwoSub n r).card = 1 := by
  let π0 := canonMidPerm n r hr3 hrn
  have hsing : sliceTwoSub n r = {π0} := by
    ext π
    rw [Finset.mem_singleton]
    constructor
    · intro hπ
      simp only [sliceTwoSub, Finset.mem_filter] at hπ
      rcases hπ with ⟨hs, _, _, hcr⟩
      rcases mem_cyclicAvoidsSlice.mp hs with ⟨hfin, _, _, hc1⟩
      rcases mem_cyclicAvoidsFinset.mp hfin with ⟨hcyc, havS, h213⟩
      have h1324 : π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423 :=
        ⟨havS perm1324 (by simp), havS PatternPerm.perm1423 (by simp)⟩
      have hprefix := card_sliceTwoSub_mid_aux1 hr3 hrn hcyc hc1 hcr h213 h1324
      have hsuffix := card_sliceTwoSub_mid_aux2 hr3 hrn hcyc hc1 hcr h1324 hprefix
      have hstd_eq : stdCyclePerm π = stdCyclePerm π0 := by
        ext i
        rw [val_stdCyclePerm_canonMidPerm]
        by_cases hir1 : i.val < r - 1
        · rw [ite_eq_left hir1]
          have hi_eq : i = ⟨i.val, i.isLt⟩ := rfl
          rw [hi_eq]; exact hprefix i.val hir1
        · rw [ite_eq_right hir1]
          by_cases hir_eq : i.val = r - 1
          · have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext hir_eq
            rw [ite_eq_left hir_eq, hi_eq, hcr]
          · rw [ite_eq_right hir_eq]
            have hrt : r + (i.val - r) < n := by have := i.isLt; omega
            have hi_eq : i = ⟨r + (i.val - r), hrt⟩ := Fin.ext (by dsimp; omega)
            have h1 := hsuffix (i.val - r) hrt
            rw [← hi_eq] at h1
            exact h1
      exact (permOfStdCycle_stdCyclePerm hcyc).symm.trans
        (congrArg permOfStdCycle hstd_eq |>.trans
          (permOfStdCycle_stdCyclePerm (isCyclicPerm_permOfStdCycle _)))
    · intro h; subst h; exact mem_canonMidPerm_sliceTwoSub hr3 hrn
  rw [hsing, Finset.card_singleton]

/-- For $n \ge 4$ (including $n \ge 6$),
$|\mathcal{A}_n(1324, 1423; 213)\big|_2^2| = 2n - 6$. -/
theorem card_cyclicAvoidsSlice_1324_1423_two {n : ℕ} (hn4 : 4 ≤ n) :
    (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 2).card =
      2 * n - 6 := by
  let posMax : Equiv.Perm (Fin n) → ℕ :=
    fun π ↦ ((stdCyclePerm π).symm ⟨n - 1, by omega⟩).val + 1
  have hmem_Icc : ∀ π ∈ cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423}
      PatternPerm.perm213 2, posMax π ∈ Finset.Icc 3 n := by
    intro π hπ
    rcases mem_cyclicAvoidsSlice.mp hπ with ⟨_, _, _, hc1⟩
    let idx := (stdCyclePerm π).symm ⟨n - 1, by omega⟩
    have hval : stdCyclePerm π idx = ⟨n - 1, by omega⟩ := (stdCyclePerm π).apply_symm_apply _
    have hne0 : idx.val ≠ 0 := fun h0 ↦ by
      have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
      rw [hidx, stdCyclePerm_zero_apply] at hval
      have : 0 = n - 1 := congrArg Fin.val hval; omega
    have hne1 : idx.val ≠ 1 := fun h1 ↦ by
      have hidx : idx = ⟨1, by omega⟩ := Fin.ext h1
      rw [hidx] at hval
      have hv : (stdCyclePerm π ⟨1, by omega⟩).val = n - 1 := congrArg Fin.val hval
      have hc1' : (stdCyclePerm π ⟨1, by omega⟩).val = 1 := hc1
      omega
    have := idx.isLt
    exact Finset.mem_Icc.mpr ⟨by dsimp [posMax, idx]; omega, by dsimp [posMax, idx]; omega⟩
  have hfiber_eq : ∀ r ∈ Finset.Icc 3 n,
      sliceTwoSub n r =
        (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 2).filter
          (fun π ↦ posMax π = r) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr3, hrn⟩
    ext π
    simp only [sliceTwoSub, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun ⟨_, _, hcr⟩ ↦ ?_, fun hpos ↦ ⟨hr3, hrn, ?_⟩⟩
    · have hs : (stdCyclePerm π).symm ⟨n - 1, by omega⟩ = ⟨r - 1, by omega⟩ :=
        ((stdCyclePerm π).symm_apply_eq).mpr (Fin.ext hcr).symm
      dsimp [posMax]; rw [hs]; dsimp; omega
    · have hs : ((stdCyclePerm π).symm ⟨n - 1, by omega⟩).val = r - 1 := by
        dsimp [posMax] at hpos; omega
      have hf : (stdCyclePerm π).symm ⟨n - 1, by omega⟩ = ⟨r - 1, by omega⟩ := Fin.ext hs
      exact congrArg Fin.val (show stdCyclePerm π ⟨r - 1, by omega⟩ = ⟨n - 1, by omega⟩ by
        rw [← hf, Equiv.apply_symm_apply])
  have hsum_part :
      (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 2).card =
        ∑ r ∈ Finset.Icc 3 n, (sliceTwoSub n r).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmem_Icc]
    exact Finset.sum_congr rfl fun r hr ↦ congrArg Finset.card (hfiber_eq r hr).symm
  rw [hsum_part]
  have hsplit1 : Finset.Icc 3 n = insert n (Finset.Ico 3 n) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit2 : Finset.Ico 3 n = insert (n - 1) (Finset.Ico 3 (n - 1)) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp),
    card_sliceTwoSub_top (by omega), card_sliceTwoSub_penult hn4]
  have hmid : ∑ r ∈ Finset.Ico 3 (n - 1), (sliceTwoSub n r).card =
      ∑ _r ∈ Finset.Ico 3 (n - 1), 1 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    exact card_sliceTwoSub_mid hr.1 (by omega)
  rw [hmid, Finset.sum_const, Nat.card_Ico]; simp only [smul_eq_mul, mul_one]; omega

private lemma avoidsPattern_perm1324_1423_contractTail_adj_iff {n r : ℕ}
    (hr4 : 4 ≤ r) (hrn : r ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : HasIncreasingTailAfterTwo r π)
    (hadj : (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - r + 2) :
    ((contractTailAfterTwo (by omega) hrn hπ).AvoidsPattern perm1324 ∧
      (contractTailAfterTwo (by omega) hrn hπ).AvoidsPattern PatternPerm.perm1423) ↔
    (π.AvoidsPattern perm1324 ∧ π.AvoidsPattern PatternPerm.perm1423) := by
  have hr2 : 2 < r := by omega
  let m := n - r + 1
  let π' := contractTailAfterTwo hr2 hrn hπ
  rcases oneLine_of_hasIncreasingTailAfterTwo hr2 hrn hπ with ⟨hstep, hlast, hcj2, h0, hu⟩
  have hcj_eq : (stdCyclePerm π ⟨r - 2, by omega⟩).val = m + 1 := by dsimp [m]; exact hadj
  have hm1_val : (π ⟨m + 1, by dsimp [m]; omega⟩).val = 1 := by
    have heq : (⟨m + 1, by dsimp [m]; omega⟩ : Fin n) = stdCyclePerm π ⟨r - 2, by omega⟩ :=
      Fin.ext hcj_eq.symm
    rw [heq]; exact hcj2
  have htaken : ∀ x : Fin n, (x.val = 0 ∨ m + 1 < x.val) → m + 1 ≤ (π x).val := by
    intro x hx; by_contra hlt
    rcases eq_or_lt_of_le (Nat.zero_le (π x).val) with hv0 | hpos
    · have : x.val = m := congrArg Fin.val (π.injective (Fin.ext (hv0.symm.trans hlast.symm)))
      rcases hx with hx0 | hxm <;> omega
    · by_cases hv1 : (π x).val = 1
      · have : x.val = (stdCyclePerm π ⟨r - 2, by omega⟩).val :=
          congrArg Fin.val (π.injective (Fin.ext (hv1.trans hcj2.symm)))
        rcases hx with hx0 | hxm <;> omega
      · have hy : (π ⟨(π x).val - 1, by omega⟩).val = (π x).val := by
          rw [hstep ((π x).val - 1) (by omega) (by omega)]; omega
        have : x.val = (π x).val - 1 := congrArg Fin.val (π.injective (Fin.ext hy.symm))
        rcases hx with hx0 | hxm <;> omega
  let embF : Fin (r - 1) → Fin n := fun u ↦
    if u.val = 0 then ⟨0, by omega⟩ else ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩
  have hemb_sm : StrictMono embF := fun a b hab ↦ by
    have hab' : a.val < b.val := hab
    have hb0 : b.val ≠ 0 := by omega
    by_cases ha0 : a.val = 0
    · rw [Fin.lt_def]; dsimp [embF]; rw [ite_eq_left ha0, ite_eq_right hb0]; dsimp; omega
    · rw [Fin.lt_def]; dsimp [embF]; rw [ite_eq_right ha0, ite_eq_right hb0]; dsimp; omega
  have hrel : ∀ u : Fin (r - 1),
      (π (embF u)).val = if (π' u).val = 0 then 1 else (π' u).val + m := fun u ↦ by
    by_cases hu0 : u.val = 0
    · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      have hge := htaken ⟨0, by omega⟩ (Or.inl rfl)
      have h0_eq : (π' u).val = (π ⟨0, by omega⟩).val - m :=
        (congrArg Fin.val (congrArg π' hu_eq)).trans h0
      dsimp [embF]; rw [ite_eq_left hu0]
      dsimp [π', m] at h0_eq hge ⊢
      have hne0 : (contractTailAfterTwo hr2 hrn hπ u).val ≠ 0 := by omega
      rw [ite_eq_right hne0]; omega
    · dsimp [embF]; rw [ite_eq_right hu0]
      have hu_π := hu u.val (by omega) u.isLt
      have hu_eq : (⟨u.val, u.isLt⟩ : Fin (r - 1)) = u := rfl
      rw [hu_eq] at hu_π
      by_cases hu1 : u.val = 1
      · have h1m : u.val + (n - r + 1) = (stdCyclePerm π ⟨r - 2, by omega⟩).val := by omega
        rw [ite_eq_left h1m] at hu_π
        have hpt : (⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩ : Fin n) =
            ⟨m + 1, by dsimp [m]; omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [ite_eq_left hu_π, hpt, hm1_val]
      · have hnem : u.val + (n - r + 1) ≠ (stdCyclePerm π ⟨r - 2, by omega⟩).val := by omega
        rw [ite_eq_right hnem] at hu_π
        have hge := htaken ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩
          (Or.inr (by dsimp [m]; omega))
        have hpi_eq : (π ⟨u.val + m, by have := u.isLt; dsimp [m]; omega⟩).val =
            (π ⟨u.val + (n - r + 1), by have := u.isLt; omega⟩).val := rfl
        rw [← hpi_eq] at hu_π
        dsimp [π', m] at hu_π hge ⊢
        have hu_ne0 : (contractTailAfterTwo hr2 hrn hπ u).val ≠ 0 := by omega
        rw [ite_eq_right hu_ne0]; omega
  have hiso : ∀ u v : Fin (r - 1), π (embF u) < π (embF v) ↔ π' u < π' v := fun u v ↦ by
    rw [Fin.lt_def, Fin.lt_def, hrel u, hrel v]
    split_ifs <;> dsimp [m] at * <;> omega
  rw [avoidsPattern_perm1324_and_perm1423_iff, avoidsPattern_perm1324_and_perm1423_iff]
  constructor
  · intro h' a b c d hab hbc hcd ⟨hac, hcb, hcd'⟩
    have hb_gt : m + 1 < b.val := by
      by_contra hle
      have hab' : a.val < b.val := hab
      have hbc' : b.val < c.val := hbc
      have hac' : (π a).val < (π c).val := hac
      have hcb' : (π c).val < (π b).val := hcb
      by_cases hbm : b.val < m
      · have hb_val : (π b).val = b.val + 1 := by
          have hb_eq : b = ⟨b.val, b.isLt⟩ := rfl
          rw [hb_eq, hstep b.val (by omega) hbm]
        by_cases hpc1 : (π c).val = 1
        · have hc_eq : c = ⟨m + 1, by dsimp [m]; omega⟩ :=
            π.injective (Fin.ext (hpc1.trans hm1_val.symm))
          have hpa0 : (π a).val = 0 := by omega
          have ha_eq : a = ⟨m, by dsimp [m]; omega⟩ :=
            π.injective (Fin.ext (hpa0.trans hlast.symm))
          have : a.val = m := congrArg Fin.val ha_eq; omega
        · have hy : (π ⟨(π c).val - 1, by omega⟩).val = (π c).val := by
            rw [hstep ((π c).val - 1) (by omega) (by omega)]; omega
          have : c.val = (π c).val - 1 := congrArg Fin.val (π.injective (Fin.ext hy.symm))
          omega
      · by_cases hbm_eq : b.val = m
        · have hb_eq : b = ⟨m, by dsimp [m]; omega⟩ := Fin.ext hbm_eq
          rw [hb_eq, hlast] at hcb'; omega
        · have hbm1 : b.val = m + 1 := by omega
          have hb_eq : b = ⟨m + 1, by dsimp [m]; omega⟩ := Fin.ext hbm1
          rw [hb_eq, hm1_val] at hcb'
          have hpc0 : (π c).val = 0 := by omega
          have hc_eq : c = ⟨m, by dsimp [m]; omega⟩ :=
            π.injective (Fin.ext (hpc0.trans hlast.symm))
          have : c.val = m := congrArg Fin.val hc_eq; omega
    have hbc' : b.val < c.val := hbc
    have hcd'' : c.val < d.val := hcd
    have hpc_ge : m + 1 ≤ (π c).val := htaken c (Or.inr (by omega))
    let a' : Fin n :=
      if 1 ≤ a.val ∧ a.val ≤ m then ⟨m + 1, by dsimp [m]; omega⟩ else a
    have ha'_lt_b : a' < b := by
      dsimp [a']; split_ifs
      · exact Fin.lt_def.mpr hb_gt
      · exact hab
    have hpa'_lt_c : π a' < π c := by
      dsimp [a']; split_ifs with ham
      · exact Fin.lt_def.mpr (by rw [hm1_val]; dsimp [m] at hpc_ge; omega)
      · exact hac
    let ua : Fin (r - 1) :=
      if a'.val = 0 then ⟨0, by omega⟩ else ⟨a'.val - m, by have := a'.isLt; dsimp [m]; omega⟩
    let ub : Fin (r - 1) := ⟨b.val - m, by have := b.isLt; dsimp [m]; omega⟩
    let uc : Fin (r - 1) := ⟨c.val - m, by have := c.isLt; dsimp [m]; omega⟩
    let ud : Fin (r - 1) := ⟨d.val - m, by have := d.isLt; dsimp [m]; omega⟩
    have hea : embF ua = a' := by
      by_cases ha0 : a'.val = 0
      · have hua : ua = ⟨0, by omega⟩ := ite_eq_left ha0
        rw [hua]; dsimp [embF]; exact Fin.ext ha0.symm
      · have ha'_ge : m + 1 ≤ a'.val := by
          dsimp [a'] at ha0 ⊢; split_ifs with h
          · dsimp; omega
          · have ha0' : a.val ≠ 0 := by
              intro heq; apply ha0; rw [ite_eq_right (by omega)]; exact heq
            omega
        have hua : ua = ⟨a'.val - m, by have := a'.isLt; dsimp [m]; omega⟩ := ite_eq_right ha0
        rw [hua]; dsimp [embF]; rw [ite_eq_right (by omega)]
        exact Fin.ext (by dsimp; omega)
    have heb : embF ub = b := by
      dsimp [embF, ub]; rw [ite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
    have hec : embF uc = c := by
      dsimp [embF, uc]; rw [ite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
    have hed : embF ud = d := by
      dsimp [embF, ud]; rw [ite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
    have hlt_sm : ∀ x y : Fin (r - 1), embF x < embF y → x < y := fun x y hxy ↦ by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
      · exact hxy.false
      · exact not_lt_of_gt hxy (hemb_sm hlt)
    exact h' ua ub uc ud
      (hlt_sm ua ub (by rw [hea, heb]; exact ha'_lt_b))
      (hlt_sm ub uc (by rw [heb, hec]; exact hbc))
      (hlt_sm uc ud (by rw [hec, hed]; exact hcd))
      ⟨(hiso ua uc).mp (by rw [hea, hec]; exact hpa'_lt_c),
       (hiso uc ub).mp (by rw [hec, heb]; exact hcb),
       (hiso uc ud).mp (by rw [hec, hed]; exact hcd')⟩
  · intro h ua ub uc ud huab hubc hucd ⟨huac, hucb, hucd'⟩
    exact h (embF ua) (embF ub) (embF uc) (embF ud)
      (hemb_sm huab) (hemb_sm hubc) (hemb_sm hucd)
      ⟨(hiso ua uc).mpr huac, (hiso uc ub).mpr hucb, (hiso uc ud).mpr hucd'⟩

/-- Unified cardinality identity for $\mathcal{A}_n^-(1324, 1423; 213)\big|_2^r$ across all
$4 \le r \le n$: $|\mathcal{A}_n^-(1324, 1423; 213)\big|_2^r| =
|\mathcal{A}_{r-1}(1324, 1423; 213)\big|_2^{r-1}|$. -/
theorem card_cyclicAvoidsSliceMinus {n r : ℕ} (hr4 : 4 ≤ r) (hrn : r ≤ n) :
    (cyclicAvoidsSliceMinus n r).card =
      (cyclicAvoidsSlice (r - 1) {perm1324, PatternPerm.perm1423} PatternPerm.perm213
        (r - 1)).card := by
  have hr2 : 2 < r := by omega
  have h_sub : ∀ π : Equiv.Perm (Fin n),
      π ∈ cyclicAvoidsSliceMinus n r →
      HasIncreasingTailAfterTwo r π ∧
        (stdCyclePerm π ⟨r - 2, by omega⟩).val = n - r + 2 := fun π hπ ↦ by
    rcases mem_cyclicAvoidsSliceMinus.mp hπ with ⟨hs, _, _, hne_top⟩
    rcases eq_or_lt_of_le hrn with rfl | hrn_lt
    · have htop_or := val_stdCyclePerm_top_slice_1324_1423 (by omega) hs
      have hc2 : (stdCyclePerm π ⟨r - 2, by omega⟩).val = 2 := by omega
      rcases mem_cyclicAvoidsSlice.mp hs with ⟨hfin, _, _, hrval⟩
      refine ⟨⟨(mem_cyclicAvoidsFinset.mp hfin).1, fun t ht ↦ ?_⟩, by omega⟩
      have ht0 : t = 0 := by omega
      subst ht0
      have heq : (⟨r - 1 + 0, ht⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq]; exact hrval
    · rcases structure_of_mem_slice_1324_1423 hr2 hrn_lt hs with
        ⟨htop, _⟩ | ⟨_, hcr_eq, _, hsuf⟩
      · exact absurd htop hne_top
      · exact ⟨hsuf, hcr_eq⟩
  refine Finset.card_bij (fun π hπ ↦ contractTailAfterTwo hr2 hrn (h_sub π hπ).1) ?_ ?_ ?_
  · intro π hπ
    rcases h_sub π hπ with ⟨hsuf, hadj⟩
    rcases mem_cyclicAvoidsFinset.mp
      (mem_cyclicAvoidsSlice.mp (mem_cyclicAvoidsSliceMinus.mp hπ).1).1 with ⟨_, hav, h213⟩
    have hpair := (avoidsPattern_perm1324_1423_contractTail_adj_iff hr4 hrn hsuf hadj).mpr
      ⟨hav perm1324 (by simp), hav PatternPerm.perm1423 (by simp)⟩
    have hr2_val :
        (stdCyclePerm (contractTailAfterTwo hr2 hrn hsuf) ⟨r - 1 - 1, by omega⟩).val = 1 := by
      rw [val_stdCyclePerm_contractTailAfterTwo_pos hr2 hrn hsuf (by dsimp; omega)]
      have heq : (⟨r - 1 - 1, by omega⟩ : Fin n) = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hadj]; omega
    refine (mem_cyclicAvoidsSlice_of_bounds (by omega) le_rfl).mpr
      ⟨mem_cyclicAvoidsFinset.mpr ⟨isCyclicPerm_contractTailAfterTwo hr2 hrn hsuf,
        fun σ hσ ↦ ?_,
        (avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff hr2 hrn hsuf).mpr h213⟩,
        hr2_val⟩
    rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
    · rw [hσ1]; exact hpair.1
    · rw [Finset.mem_singleton.mp hσ2]; exact hpair.2
  · intro π1 hπ1 π2 hπ2 heq
    have h1 : expandTailAfterTwo hr2 hrn (contractTailAfterTwo hr2 hrn (h_sub π1 hπ1).1) = π1 :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hr2 hrn).left_inv ⟨π1, (h_sub π1 hπ1).1⟩)
    have h2 : expandTailAfterTwo hr2 hrn (contractTailAfterTwo hr2 hrn (h_sub π2 hπ2).1) = π2 :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hr2 hrn).left_inv ⟨π2, (h_sub π2 hπ2).1⟩)
    rw [← h1, ← h2, heq]
  · intro π' hπ'
    rcases mem_cyclicAvoidsSlice.mp hπ' with ⟨hfin', _, _, hrval'⟩
    rcases mem_cyclicAvoidsFinset.mp hfin' with ⟨hcyc', hav', h213'⟩
    have hsuf := hasIncreasingTailAfterTwo_expandTailAfterTwo hr2 hrn π'
    have hright : contractTailAfterTwo hr2 hrn hsuf = π' :=
      Subtype.mk_eq_mk.mp ((tailAfterTwoEquiv hr2 hrn).right_inv ⟨π', hcyc'⟩)
    have hadj : (stdCyclePerm (expandTailAfterTwo hr2 hrn π') ⟨r - 2, by omega⟩).val =
        n - r + 2 := by
      rw [val_stdCyclePerm_expandTailAfterTwo_before hr2 hrn π' (by dsimp; omega)
        (by dsimp; omega)]
      have heq : (⟨r - 2, by omega⟩ : Fin (r - 1)) = ⟨r - 1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, hrval']; omega
    have hpair := (avoidsPattern_perm1324_1423_contractTail_adj_iff hr4 hrn hsuf hadj).mp
      ⟨by rw [hright]; exact hav' perm1324 (by simp),
       by rw [hright]; exact hav' PatternPerm.perm1423 (by simp)⟩
    have h213 := (avoidsPattern_perm213_stdCyclePerm_contractTailAfterTwo_iff hr2 hrn hsuf).mp
      (by rw [hright]; exact h213')
    have hr_val : (stdCyclePerm (expandTailAfterTwo hr2 hrn π') ⟨r - 1, by omega⟩).val = 1 := by
      have h0 := hsuf.2 0 (by omega)
      have heq : (⟨r - 1 + 0, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp)
      rw [heq] at h0; exact h0
    refine ⟨expandTailAfterTwo hr2 hrn π', ?_, hright⟩
    refine mem_cyclicAvoidsSliceMinus.mpr
      ⟨(mem_cyclicAvoidsSlice_of_bounds (by omega) hrn).mpr
        ⟨mem_cyclicAvoidsFinset.mpr ⟨hsuf.1, fun σ hσ ↦ ?_, h213⟩, hr_val⟩,
        hr4, hrn, by omega⟩
    rcases Finset.mem_insert.mp hσ with hσ1 | hσ2
    · rw [hσ1]; exact hpair.1
    · rw [Finset.mem_singleton.mp hσ2]; exact hpair.2

/-- Top case $r = n$: $|\mathcal{A}_n^-(1324, 1423; 213)\big|_2^n| =
|\mathcal{A}_{n-1}(1324, 1423; 213)\big|_2^{n-1}|$ for $n \ge 4$ (including $n \ge 6$). -/
theorem card_cyclicAvoidsSliceMinus_top {n : ℕ} (hn4 : 4 ≤ n) :
    (cyclicAvoidsSliceMinus n n).card =
      (cyclicAvoidsSlice (n - 1) {perm1324, PatternPerm.perm1423} PatternPerm.perm213
        (n - 1)).card :=
  card_cyclicAvoidsSliceMinus hn4 le_rfl

/-- Interior case $4 \le r < n$: $|\mathcal{A}_n^-(1324, 1423; 213)\big|_2^r| =
|\mathcal{A}_{r-1}(1324, 1423; 213)\big|_2^{r-1}|$. -/
theorem card_cyclicAvoidsSliceMinus_lt {n r : ℕ} (hr4 : 4 ≤ r) (hrn : r < n) :
    (cyclicAvoidsSliceMinus n r).card =
      (cyclicAvoidsSlice (r - 1) {perm1324, PatternPerm.perm1423} PatternPerm.perm213
        (r - 1)).card :=
  card_cyclicAvoidsSliceMinus hr4 hrn.le

/-- For every integer $n \ge 3$,
$|\mathcal{A}_n(1324, 1423; 213)\big|_2^n| = n - 2$. -/
theorem card_cyclicAvoidsSlice_1324_1423_top {n : ℕ} (hn3 : 3 ≤ n) :
    (cyclicAvoidsSlice n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 n).card =
      n - 2 := by
  induction n, hn3 using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [card_cyclicAvoidsSlice_eq_plus_add_minus (by omega) le_rfl,
      card_cyclicAvoidsSlicePlus_top (by omega),
      card_cyclicAvoidsSliceMinus_top (by omega),
      show m + 1 - 1 = m by omega, ih]; omega

private lemma sum_Icc_one_choose_two {k : ℕ} :
    ∑ i ∈ Finset.Icc 1 k, i = (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hch : (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := by
      have h := Nat.choose_succ_succ (k + 1) 1
      rw [Nat.choose_one_right] at h
      exact h
    rw [Finset.sum_Icc_succ_top (by omega), ih, add_comm, ← hch]

/-- Resolution of the second conjecture: for every integer $n \ge 3$,
$a_n(1324, 1423; 213) = a_n(1324, 1342; 312) = \binom{n}{3} + 1$. -/
theorem cyclicAvoidsCount_1324_1423_213 {n : ℕ} (hn : 3 ≤ n) :
    cyclicAvoidsCount n {perm1324, PatternPerm.perm1423} PatternPerm.perm213 =
        n.choose 3 + 1 ∧
      cyclicAvoidsCount n {perm1324, perm1342} PatternPerm.perm312 =
        n.choose 3 + 1 := by
  suffices hmain : ∀ m : ℕ, 3 ≤ m →
      cyclicAvoidsCount m {perm1324, PatternPerm.perm1423} PatternPerm.perm213 =
        m.choose 3 + 1 by
    have h213 := hmain n hn
    refine ⟨h213, ?_⟩
    have hsym := cyclicAvoidsCount_pair_perm213_eq_perm312 n perm1324 PatternPerm.perm1423
    rw [inv_perm1324, inv_perm1423_eq_perm1342] at hsym
    rw [← hsym, h213]
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases le_or_gt m 4 with hm4 | hm5
    · interval_cases m <;> decide
    · have hIcc : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hIco_eq : Finset.Ico 4 (m + 1) = Finset.Icc 4 m := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have hsplit : ∑ k ∈ Finset.Ico 2 (m + 1),
          (cyclicAvoidsSlice m {perm1324, PatternPerm.perm1423} PatternPerm.perm213 k).card =
          (cyclicAvoidsSlice m {perm1324, PatternPerm.perm1423} PatternPerm.perm213 2).card +
            ((cyclicAvoidsSlice m {perm1324, PatternPerm.perm1423} PatternPerm.perm213 3).card +
              ∑ k ∈ Finset.Ico 4 (m + 1),
                (cyclicAvoidsSlice m {perm1324, PatternPerm.perm1423}
                  PatternPerm.perm213 k).card) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show 2 + 1 = 3 from rfl,
          Finset.sum_eq_sum_Ico_succ_bot (by omega), show 3 + 1 = 4 from rfl]
      rw [cyclicAvoidsCount_eq_sum_slice (by omega), hIcc, hsplit, hIco_eq,
        card_cyclicAvoidsSlice_1324_1423_two (by omega),
        card_cyclicAvoidsSlice_1324_1423_three (by omega),
        ih (m - 2) (by omega) (by omega)]
      have hplus_minus :
          ∑ r ∈ Finset.Icc 4 m,
              (cyclicAvoidsSlice m {perm1324, PatternPerm.perm1423} PatternPerm.perm213 r).card =
            (∑ r ∈ Finset.Icc 4 m, (cyclicAvoidsSlicePlus m r).card) +
              (∑ r ∈ Finset.Icc 4 m, (cyclicAvoidsSliceMinus m r).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rcases Finset.mem_Icc.mp hr with ⟨hr4, hrm⟩
        exact card_cyclicAvoidsSlice_eq_plus_add_minus hr4 hrm
      have hminus_sum :
          ∑ r ∈ Finset.Icc 4 m, (cyclicAvoidsSliceMinus m r).card = (m - 2).choose 2 := by
        have hbij : ∑ r ∈ Finset.Icc 4 m, (cyclicAvoidsSliceMinus m r).card =
            ∑ k ∈ Finset.Icc 1 (m - 3), k := by
          refine Finset.sum_bij (fun r _ ↦ r - 3) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
          · intro r1 hr1 r2 hr2 heq; rw [Finset.mem_Icc] at hr1 hr2; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr
            rcases Finset.mem_Icc.mp hr with ⟨hr4, hrm⟩
            rw [card_cyclicAvoidsSliceMinus hr4 hrm,
              card_cyclicAvoidsSlice_1324_1423_top (by omega)]; omega
        rw [hbij, sum_Icc_one_choose_two, show m - 3 + 1 = m - 2 by omega]
      rw [hplus_minus, sum_card_cyclicAvoidsSlicePlus (by omega), hminus_sum]
      have hm1 : (m - 3) + 1 = m - 2 := by omega
      have hm2 : (m - 2) + 1 = m - 1 := by omega
      have hm3 : (m - 1) + 1 = m := by omega
      have hc1 : (m - 2).choose 2 = (m - 3).choose 2 + (m - 3) := by
        simpa [hm1, Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (m - 3) 1
      have hc2 : (m - 1).choose 2 = (m - 2).choose 2 + (m - 2) := by
        simpa [hm2, Nat.choose_one_right, add_comm] using Nat.choose_succ_succ (m - 2) 1
      have hc3 : (m - 1).choose 3 = (m - 2).choose 3 + (m - 2).choose 2 := by
        simpa [hm2, add_comm] using Nat.choose_succ_succ (m - 2) 2
      have hc4 : m.choose 3 = (m - 1).choose 3 + (m - 1).choose 2 := by
        simpa [hm3, add_comm] using Nat.choose_succ_succ (m - 1) 2
      omega

/-- Non-degenerate intended-domain witness at $n = 6$: both `cyclicAvoidsSlicePlus 6 4` and
`cyclicAvoidsSliceMinus 6 5` have cardinality `2` (hence are nonempty), and
$a_6(1324, 1423; 213) = \binom{6}{3} + 1 = 21$. -/
theorem cyclicAvoidsCount_1324_1423_213_six :
    (cyclicAvoidsSlicePlus 6 4).Nonempty ∧
      (cyclicAvoidsSlicePlus 6 4).card = 2 ∧
      (cyclicAvoidsSliceMinus 6 5).Nonempty ∧
      (cyclicAvoidsSliceMinus 6 5).card = 2 ∧
      cyclicAvoidsCount 6 {perm1324, PatternPerm.perm1423} PatternPerm.perm213 = 21 := by
  have hp : (cyclicAvoidsSlicePlus 6 4).card = 2 :=
    card_cyclicAvoidsSlicePlus_lt (n := 6) (r := 4) (by decide) (by decide)
  have hm : (cyclicAvoidsSliceMinus 6 5).card = 2 := by
    rw [card_cyclicAvoidsSliceMinus_lt (n := 6) (r := 5) (by decide) (by decide),
      card_cyclicAvoidsSlice_1324_1423_top (by decide)]
  have hc : cyclicAvoidsCount 6 {perm1324, PatternPerm.perm1423} PatternPerm.perm213 = 21 := by
    simpa [show Nat.choose 6 3 + 1 = 21 by decide] using
      (cyclicAvoidsCount_1324_1423_213 (n := 6) (by decide)).1
  exact ⟨Finset.card_pos.mp (by omega), hp, Finset.card_pos.mp (by omega), hm, hc⟩

end Section4b

end Papers.arxiv_2505_02045
