module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10758.Defs
public import Papers.arxiv_2506_10758.SmallPolytopesCycleTools

/-!
# Rotated Cycle Disprover and Branch-and-Bound Bounds for `EL(n)`

This module provides the rotated Hamiltonian-cycle search (`hasHamCycleShifted`) and the
divisibility/parity branch-and-bound violator enumerator (`collectViolators`) used to certify
all facet inequalities of small edge-length polytopes `EL(6)` through `EL(14)` under standard
Lean axioms.

## Main declarations

* `hasHamCycleAux`, `minNonZeroIdx`, `hasHamCycleShifted`, `passesDivAndParity`,
  `collectViolatorsAux`, `collectViolators`: computational checkers exposed for `decide`.
* `hasHamCycleShifted_of_mem_elCycleGenerators`,
  `not_mem_elCycleGenerators_of_hasHamCycleShifted_false`: soundness of the rotated DFS disprover.
* `forall_sum_mul_ge_of_forbidden`: reduction of `b ≤ ∑ i, w i * x i` on `EL(n)` to checking
  finitely many vectors returned by `collectViolators`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_10758

section ComputationalViolators

/-- Bounded DFS checking whether any shifted Hamiltonian cycle on `Fin n` starting `0 → l0 + 1`
realizes the remaining edge-length budget `rem`. -/
def hasHamCycleAux (n : ℕ) (rem : List ℕ) (fuel curr : ℕ) (vis : List Bool) : Bool :=
  match fuel with
  | 0 => false
  | step + 1 =>
    if step == 0 then
      let l := cycleDistNat n curr 0 - 1
      rem.getD l 0 > 0
    else
      let d := n / 2
      (List.range d).any fun l ↦
        let cnt := rem.getD l 0
        if cnt == 0 then false
        else
          let s := l + 1
          let nxt1 := (curr + s) % n
          let ok1 := !(vis.getD nxt1 true) &&
            hasHamCycleAux n (rem.set l (cnt - 1)) step nxt1 (vis.set nxt1 true)
          if ok1 then true
          else if s * 2 == n then false
          else
            let nxt2 := (curr + n - s) % n
            !(vis.getD nxt2 true) &&
              hasHamCycleAux n (rem.set l (cnt - 1)) step nxt2 (vis.set nxt2 true)

/-- Index of the smallest positive count in `l` (or `0` if empty). -/
def minNonZeroIdx (l : List ℕ) : ℕ :=
  let pairs := l.zipIdx.filter (fun p ↦ p.1 > 0)
  match pairs with
  | [] => 0
  | p0 :: ps => (ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0).2

/-- Rotated/reversed Hamiltonian-cycle existence test for `vec` on `Fin n`. -/
def hasHamCycleShifted (n : ℕ) (vec : List ℕ) : Bool :=
  let l0 := minNonZeroIdx vec
  let cnt0 := vec.getD l0 0
  let v1 := (l0 + 1) % n
  let vis := ((List.replicate n false).set 0 true).set v1 true
  hasHamCycleAux n (vec.set l0 (cnt0 - 1)) (n - 1) v1 vis

/-- Divisibility and even-`n` odd-length parity test for a candidate edge-length vector `vec`. -/
def passesDivAndParity (n : ℕ) (divs vec : List ℕ) : Bool :=
  (divs.all fun q ↦
    let s := ((List.range (n / 2)).filter fun i ↦ (i + 1) % q == 0).foldl
      (fun acc i ↦ acc + vec.getD i 0) 0
    s ≤ n - q) &&
  (if n % 2 == 0 then
    let odds := ((List.range (n / 2)).filter fun i ↦ (i + 1) % 2 == 1).foldl
      (fun acc i ↦ acc + vec.getD i 0) 0
    odds % 2 == 0
  else true)

/-- Structural enumerator collecting all `div + parity` admissible integer vectors `vec` of sum
`n` satisfying `dot w vec < remW + 1`. -/
def collectViolatorsAux (n : ℕ) (divs : List ℕ) (remSum remW : ℕ) (acc : List ℕ) :
    List ℕ → List (List ℕ)
  | [] => []
  | [_] =>
    let vec := acc.reverse ++ [remSum]
    if passesDivAndParity n divs vec then [vec] else []
  | wi :: rest =>
    if wi == 0 then []
    else
      let bound := min remSum (remW / wi)
      (List.range (bound + 1)).flatMap fun v ↦
        collectViolatorsAux n divs (remSum - v) (remW - wi * v) (v :: acc) rest

/-- All `div + parity` admissible edge-length vectors on `n` vertices with `dot w x < b`. -/
def collectViolators (n : ℕ) (divs w : List ℕ) (b : ℕ) : List (List ℕ) :=
  if b == 0 then [] else collectViolatorsAux n divs n (b - 1) [] w

end ComputationalViolators

end Papers.arxiv_2506_10758

public section

namespace Papers.arxiv_2506_10758

section ViolatorProofs

private lemma fin_val_one' {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 :=
  Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)

private lemma getD_of_length_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_set_eq {l : List ℕ} {i j : ℕ} {a : ℕ} (hi : i < l.length) :
    (l.set i a).getD j 0 = if j = i then a else l.getD j 0 := by
  by_cases hji : j = i
  · subst hji
    have hi' : j < (l.set j a).length := by simp [hi]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, getD_of_length_eq _ hi', List.getElem_set_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    by_cases hj : j < l.length
    · have hj' : j < (l.set i a).length := by simp [hj]
      rw [getD_of_length_eq _ hj', getD_of_length_eq _ hj, List.getElem_set_ne (Ne.symm hji)]
    · simp only [List.getD_eq_getElem?_getD]
      have h1 : (l.set i a)[j]? = none := List.getElem?_eq_none (by simp; omega)
      have h2 : l[j]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private lemma getD_set_bool_eq {l : List Bool} {i j : ℕ} {a : Bool} (hi : i < l.length) :
    (l.set i a).getD j true = if j = i then a else l.getD j true := by
  by_cases hji : j = i
  · subst hji
    have hi' : j < (l.set j a).length := by simp [hi]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi', List.getElem_set_self, Option.getD_some]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    by_cases hj : j < l.length
    · have hj' : j < (l.set i a).length := by simp [hj]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj,
        List.getElem_set_ne (Ne.symm hji)]
    · simp only [List.getD_eq_getElem?_getD]
      have h1 : (l.set i a)[j]? = none := List.getElem?_eq_none (by simp; omega)
      have h2 : l[j]? = none := List.getElem?_eq_none (by omega)
      rw [h1, h2]

private lemma foldl_best_mem (p0 : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0 ∈ p0 :: ps := by
  induction ps generalizing p0 with
  | nil => simp
  | cons q qs ih =>
    dsimp [List.foldl]
    split_ifs
    · exact List.mem_cons_of_mem _ (ih q)
    · have hm := ih p0
      cases List.mem_cons.mp hm with
      | inl heq => rw [heq]; exact List.mem_cons_self
      | inr htail => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)

private lemma hasHamCycleAux_sound_zero {n : ℕ} [NeZero n] :
    ∀ (fuel : ℕ) (seq : ℕ → Fin n) (rem : List ℕ) (vis : List Bool),
      rem.length = n / 2 → vis.length = n →
      (∀ t, 1 ≤ t → t ≤ fuel → vis.getD (seq t).val true = false) →
      (∀ a b, a < b → b ≤ fuel → seq a ≠ seq b) →
      seq fuel ≠ 0 →
      (∀ l : Fin (n / 2),
        (Finset.univ.filter fun j : Fin fuel ↦
          cycleDist n (seq j.val) (seq (j.val + 1)) = l.val + 1).card +
          (if cycleDist n (seq fuel) 0 = l.val + 1 then 1 else 0) ≤
            rem.getD l.val 0) →
      hasHamCycleAux n rem (fuel + 1) (seq 0).val vis = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro seq rem vis _ _ _ _ hne0 hbud
    dsimp [hasHamCycleAux]
    simp only [gt_iff_lt]
    have hcd_pos : 0 < cycleDist n (seq 0) 0 :=
      Nat.pos_of_ne_zero fun hz ↦ hne0 (cycleDist_eq_zero_iff.mp hz)
    have hcd_le : cycleDist n (seq 0) 0 ≤ n / 2 := cycleDist_le_half _ _
    let l : Fin (n / 2) := ⟨cycleDist n (seq 0) 0 - 1, by omega⟩
    have hl := hbud l
    have h0 : (0 : Fin n).val = 0 := rfl
    have heq_idx : cycleDistNat n (seq 0).val 0 - 1 = l.val := by
      rw [← h0, cycleDistNat_eq]; rfl
    rw [heq_idx]
    have hif : (if cycleDist n (seq 0) 0 = l.val + 1 then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [l]; omega) h
    rw [hif] at hl
    exact decide_eq_true (by omega)
  | succ fuel ih =>
    intro seq rem vis hrem hvis_len hvis hinj hne0 hbud
    have hne01 : seq 0 ≠ seq 1 := hinj 0 1 (by omega) (by omega)
    have hcd_pos : 0 < cycleDist n (seq 0) (seq 1) :=
      Nat.pos_of_ne_zero fun hz ↦ hne01 (cycleDist_eq_zero_iff.mp hz)
    have hcd_le : cycleDist n (seq 0) (seq 1) ≤ n / 2 := cycleDist_le_half _ _
    let l₀ : Fin (n / 2) := ⟨cycleDist n (seq 0) (seq 1) - 1, by omega⟩
    have hl0_eq : l₀.val + 1 = cycleDist n (seq 0) (seq 1) := by dsimp [l₀]; omega
    have hcnt_pos : 0 < rem.getD l₀.val 0 := by
      have h0 := hbud l₀
      have h1 : 1 ≤ (Finset.univ.filter fun j : Fin (fuel + 1) ↦
          cycleDist n (seq j.val) (seq (j.val + 1)) = l₀.val + 1).card :=
        Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hl0_eq.symm⟩⟩
      omega
    have hvis1 : vis.getD (seq 1).val true = false := hvis 1 (by omega) (by omega)
    have hrec : hasHamCycleAux n (rem.set l₀.val (rem.getD l₀.val 0 - 1)) (fuel + 1)
        (seq 1).val (vis.set (seq 1).val true) = true := by
      refine ih (fun t ↦ seq (t + 1)) (rem.set l₀.val (rem.getD l₀.val 0 - 1))
        (vis.set (seq 1).val true) (by simp [hrem]) (by simp [hvis_len]) ?_ ?_ hne0 ?_
      · intro t ht1 ht2
        have hneq : (seq (t + 1)).val ≠ (seq 1).val := fun hv ↦
          hinj 1 (t + 1) (by omega) (by omega) (Fin.ext hv).symm
        rw [getD_set_bool_eq (by rw [hvis_len]; exact (seq 1).isLt),
          ite_eq_right_iff.mpr fun h ↦ absurd h hneq]
        exact hvis (t + 1) (by omega) (by omega)
      · intro a b hab hb
        exact hinj (a + 1) (b + 1) (by omega) (by omega)
      · intro l
        rw [getD_set_eq (by rw [hrem]; exact l₀.isLt)]
        have hb := hbud l
        let S0 := Finset.univ.filter fun j : Fin (fuel + 1) ↦
          cycleDist n (seq j.val) (seq (j.val + 1)) = l.val + 1
        let S1 := Finset.univ.filter fun j : Fin fuel ↦
          cycleDist n (seq (j.val + 1)) (seq (j.val + 1 + 1)) = l.val + 1
        have hmap : S1.image (Fin.succ : Fin fuel → Fin (fuel + 1)) ⊆ S0 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        have hcard_le : S1.card ≤ S0.card := by
          rw [← Finset.card_image_of_injective S1 (Fin.succ_injective (n := fuel))]
          exact Finset.card_le_card hmap
        by_cases hll0 : l = l₀
        · subst hll0
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have h0not : (0 : Fin (fuel + 1)) ∉ S1.image (Fin.succ : Fin fuel → Fin (fuel + 1)) := by
            simp [Fin.succ_ne_zero]
          have h0mem : (0 : Fin (fuel + 1)) ∈ S0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0_eq.symm⟩
          have hss : S1.image (Fin.succ : Fin fuel → Fin (fuel + 1)) ⊂ S0 :=
            ⟨hmap, fun hsub ↦ h0not (hsub h0mem)⟩
          have hlt := Finset.card_lt_card hss
          rw [Finset.card_image_of_injective S1 (Fin.succ_injective (n := fuel))] at hlt
          dsimp [S0, S1] at hlt hb ⊢
          omega
        · have hvne : l.val ≠ l₀.val := fun h ↦ hll0 (Fin.ext h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvne]
          dsimp [S0, S1] at hcard_le hb ⊢
          omega
    change (if ((fuel + 1 : ℕ) == 0) then _ else
      (List.range (n / 2)).any fun l ↦
        if rem.getD l 0 == 0 then false
        else
          let s := l + 1
          let nxt1 := ((seq 0).val + s) % n
          let ok1 := !(vis.getD nxt1 true) &&
            hasHamCycleAux n (rem.set l (rem.getD l 0 - 1)) (fuel + 1) nxt1 (vis.set nxt1 true)
          if ok1 then true
          else if s * 2 == n then false
          else
            let nxt2 := ((seq 0).val + n - s) % n
            !(vis.getD nxt2 true) &&
              hasHamCycleAux n (rem.set l (rem.getD l 0 - 1)) (fuel + 1) nxt2
                (vis.set nxt2 true)) = true
    have hfuel_ne : ((fuel + 1 : ℕ) == 0) = false := beq_false_of_ne (Nat.succ_ne_zero fuel)
    simp only [hfuel_ne, Bool.false_eq_true, ite_false, List.any_eq_true]
    refine ⟨l₀.val, List.mem_range.mpr l₀.isLt, ?_⟩
    have hcnt_ne : (rem.getD l₀.val 0 == 0) = false := beq_false_of_ne (by omega)
    simp only [hcnt_ne, Bool.false_eq_true, ite_false]
    have hstep_branch :
        ((seq 0).val + (l₀.val + 1)) % n = (seq 1).val ∨
        ((l₀.val + 1) * 2 ≠ n ∧ ((seq 0).val + n - (l₀.val + 1)) % n = (seq 1).val) := by
      have h1 := hl0_eq.symm
      rw [cycleDist_def] at h1
      rcases min_cases (seq 1 - seq 0).val (seq 0 - seq 1).val with ⟨hm, _⟩ | ⟨hm, _⟩
      · left
        rw [hm] at h1
        have hmod : ((seq 0).val + (seq 1 - seq 0).val) % n = (seq 1).val := by
          have : seq 0 + (seq 1 - seq 0) = seq 1 := add_sub_cancel _ _
          have := congrArg Fin.val this
          rwa [Fin.val_add] at this
        rwa [h1] at hmod
      · right
        rw [hm] at h1
        have hsub : (seq 1 - seq 0).val + (seq 0 - seq 1).val = n := by
          rcases lt_or_gt_of_ne hne01 with hlt | hgt
          · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_le.mpr hlt.le]; omega
          · rw [Fin.coe_sub_iff_le.mpr hgt.le, Fin.coe_sub_iff_lt.mpr hgt]; omega
        refine ⟨by omega, ?_⟩
        have hsub_fin : seq 0 - (seq 0 - seq 1) = seq 1 := sub_sub_cancel _ _
        have hv := congrArg Fin.val hsub_fin
        rw [Fin.sub_def] at hv
        have hlt_sub : (seq 0 - seq 1).val < n := (seq 0 - seq 1).isLt
        have heq_sub : n - (seq 0 - seq 1).val + (seq 0).val =
            (seq 0).val + n - (seq 0 - seq 1).val := by omega
        dsimp at hv
        rw [heq_sub, h1] at hv
        exact hv
    have hbranch1 : ((seq 0).val + (l₀.val + 1)) % n = (seq 1).val →
        (!(vis.getD (((seq 0).val + (l₀.val + 1)) % n) true) &&
          hasHamCycleAux n (rem.set l₀.val (rem.getD l₀.val 0 - 1)) (fuel + 1)
            (((seq 0).val + (l₀.val + 1)) % n) (vis.set (((seq 0).val + (l₀.val + 1)) % n) true)) =
          true := by
      intro hnxt
      rw [hnxt, hvis1, hrec]; rfl
    rcases hstep_branch with hb1 | ⟨hne2, hb2⟩
    · rw [hbranch1 hb1]; rfl
    · by_cases hok1 :
          (!(vis.getD (((seq 0).val + (l₀.val + 1)) % n) true) &&
            hasHamCycleAux n (rem.set l₀.val (rem.getD l₀.val 0 - 1)) (fuel + 1)
              (((seq 0).val + (l₀.val + 1)) % n)
              (vis.set (((seq 0).val + (l₀.val + 1)) % n) true)) = true
      · rw [hok1]; rfl
      · have hfk : (!(vis.getD (((seq 0).val + (l₀.val + 1)) % n) true) &&
            hasHamCycleAux n (rem.set l₀.val (rem.getD l₀.val 0 - 1)) (fuel + 1)
              (((seq 0).val + (l₀.val + 1)) % n)
              (vis.set (((seq 0).val + (l₀.val + 1)) % n) true)) = false :=
          Bool.eq_false_iff.mpr hok1
        have hbeq_f : ((l₀.val + 1) * 2 == n) = false := beq_false_of_ne hne2
        simp only [hfk, Bool.false_eq_true, ite_false, hbeq_f, hb2, hvis1, hrec]; rfl

/-- If `natListToRealVec (n / 2) vec ∈ elCycleGenerators n` (`3 ≤ n` and `vec.length = n / 2`),
then `hasHamCycleShifted n vec = true`. -/
theorem hasHamCycleShifted_of_mem_elCycleGenerators {n : ℕ} (hn : 3 ≤ n) (vec : List ℕ)
    (hlen : vec.length = n / 2)
    (hx : natListToRealVec (n / 2) vec ∈ elCycleGenerators n) :
    hasHamCycleShifted n vec = true := by
  let _ : NeZero n := ⟨by omega⟩
  rw [mem_elCycleGenerators_iff] at hx
  obtain ⟨u, p, hp, hpvec⟩ := hx
  obtain ⟨v, hv_inj, hpv⟩ := exists_seq_of_isHamiltonianCycle hn hp
  have hv_card (k : Fin (n / 2)) :
      (Finset.univ.filter fun i : Fin n ↦ cycleDist n (v i) (v (i + 1)) = k.val + 1).card =
        vec.getD k.val 0 := by
    have h1 := congrFun hpvec k
    rw [natListToRealVec_apply] at h1
    rw [hpv k] at h1
    exact Nat.cast_injective h1.symm
  let pairs := vec.zipIdx.filter (fun p ↦ p.1 > 0)
  have hpairs_ne : pairs ≠ [] := by
    intro hemp
    have hsum_vec : (∑ k : Fin (n / 2), vec.getD k.val 0) = n := by
      have : (∑ k : Fin (n / 2), (vec.getD k.val 0 : ℝ)) = n :=
        (nonneg_and_sum_eq_of_mem_elCycleGenerators
          (mem_elCycleGenerators_iff.mpr ⟨u, p, hp, hpvec⟩)).2
      exact_mod_cast this
    have hzero : ∀ k : Fin (n / 2), vec.getD k.val 0 = 0 := by
      intro k; by_contra hpos
      have hk_lt : k.val < vec.length := by rw [hlen]; exact k.isLt
      have hmem : (vec[k.val], k.val) ∈ pairs := by
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · have hltz : k.val < (vec.zipIdx 0).length := by simp [hk_lt]
          have hgz := List.getElem_zipIdx (j := 0) hltz
          rw [Nat.zero_add] at hgz
          rw [← hgz]
          exact List.getElem_mem hltz
        · rw [getD_of_length_eq _ hk_lt] at hpos; exact decide_eq_true (Nat.pos_of_ne_zero hpos)
      rw [hemp] at hmem; cases hmem
    have h0sum : (∑ k : Fin (n / 2), vec.getD k.val 0) = 0 := Finset.sum_eq_zero fun k _ ↦ hzero k
    omega
  let l₀ := minNonZeroIdx vec
  have hl0_info : l₀ < vec.length ∧ 0 < vec.getD l₀ 0 := by
    rcases hp_eq : pairs with _ | ⟨p0, ps⟩
    · exact absurd hp_eq hpairs_ne
    · have hl0_def : l₀ = (ps.foldl (fun (best p : ℕ × ℕ) ↦
          if p.1 < best.1 then p else best) p0).2 := by
        dsimp [l₀, minNonZeroIdx]
        change (match pairs with
          | [] => 0
          | p0 :: ps => (ps.foldl (fun (best p : ℕ × ℕ) ↦
              if p.1 < best.1 then p else best) p0).2) = _
        rw [hp_eq]
      have hmem : (ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0) ∈ pairs := by
        rw [hp_eq]; exact foldl_best_mem p0 ps
      have hzip_mem : (ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0) ∈ vec.zipIdx :=
        (List.mem_filter.mp hmem).1
      have hgt_best : decide ((ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0).1 > 0) =
          true := (List.mem_filter.mp hmem).2
      have hzip_info := List.mem_zipIdx hzip_mem
      have hlt_b : (ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0).2 < vec.length :=
        by omega
      rw [hl0_def]
      refine ⟨hlt_b, ?_⟩
      rw [getD_of_length_eq _ hlt_b]
      have hfst : (ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0).1 =
          vec[(ps.foldl (fun best p ↦ if p.1 < best.1 then p else best) p0).2] := by
        simpa [Nat.sub_zero] using hzip_info.2.2
      rw [← hfst]
      exact decide_eq_true_eq.mp hgt_best
  have hl0_lt : l₀ < n / 2 := by rw [← hlen]; exact hl0_info.1
  let l0Fin : Fin (n / 2) := ⟨l₀, hl0_lt⟩
  have hl0_pos : 0 < vec.getD l₀ 0 := hl0_info.2
  have hex_step : ∃ i₀ : Fin n, cycleDist n (v i₀) (v (i₀ + 1)) = l₀ + 1 := by
    have hcpos := hv_card l0Fin
    have : 0 < (Finset.univ.filter fun i : Fin n ↦
        cycleDist n (v i) (v (i + 1)) = l0Fin.val + 1).card := by
      rw [hcpos]; exact hl0_pos
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp this
    exact ⟨i₀, (Finset.mem_filter.mp hi₀).2⟩
  obtain ⟨i₀, hi₀⟩ := hex_step
  have hl0_sum : (v (i₀ + 1) - v i₀).val = l₀ + 1 ∨ (v i₀ - v (i₀ + 1)).val = l₀ + 1 := by
    rw [cycleDist_def] at hi₀
    rcases min_cases (v (i₀ + 1) - v i₀).val (v i₀ - v (i₀ + 1)).val with ⟨hm, _⟩ | ⟨hm, _⟩
    · left; rw [← hm, hi₀]
    · right; rw [← hm, hi₀]
  let dir : Bool := decide ((v (i₀ + 1) - v i₀).val = l₀ + 1)
  have hdir : (dir = true → (v (i₀ + 1) - v i₀).val = l₀ + 1) ∧
      (dir = false → (v i₀ - v (i₀ + 1)).val = l₀ + 1) := by
    refine ⟨fun h ↦ decide_eq_true_eq.mp h, fun h ↦ ?_⟩
    exact hl0_sum.resolve_left (decide_eq_false_iff_not.mp h)
  have hn_half : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  have hl0_lt_n : l₀ + 1 < n := by omega
  let seq : ℕ → Fin n := fun t ↦
    if dir then v (i₀ + 1 + ⟨t % n, Nat.mod_lt _ (by omega)⟩) - v i₀
    else v (i₀ - ⟨t % n, Nat.mod_lt _ (by omega)⟩) - v (i₀ + 1)
  have hseq0 : seq 0 = ⟨(l₀ + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    dsimp [seq]
    cases hd : dir
    · simp only [Bool.false_eq_true, ite_false]; apply Fin.ext
      change (v (i₀ - 0) - v (i₀ + 1)).val = (l₀ + 1) % n
      rw [sub_zero, hdir.2 hd, Nat.mod_eq_of_lt hl0_lt_n]
    · simp only [ite_true]; apply Fin.ext
      change (v (i₀ + 1 + 0) - v i₀).val = (l₀ + 1) % n
      rw [add_zero, hdir.1 hd, Nat.mod_eq_of_lt hl0_lt_n]
  have hseq_inj : ∀ a b, a < b → b ≤ n - 2 → seq a ≠ seq b := by
    intro a b hab hb heq
    have hinj' : (⟨a % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨b % n, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [seq] at heq
      cases hd : dir
      · simp only [hd, Bool.false_eq_true, ite_false] at heq
        exact sub_right_inj.mp (hv_inj (sub_left_inj.mp heq))
      · simp only [hd, ite_true] at heq
        exact add_left_cancel (hv_inj (sub_left_inj.mp heq))
    have hv1 := congrArg Fin.val hinj'
    dsimp at hv1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
    omega
  have hseq_pos : ∀ t, t ≤ n - 2 → seq t ≠ 0 := by
    intro t ht h0
    have h0' : (⟨t % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(n - 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      dsimp [seq] at h0
      cases hd : dir
      · simp only [hd, Bool.false_eq_true, ite_false] at h0
        have h1 : i₀ - ⟨t % n, Nat.mod_lt _ (by omega)⟩ = i₀ + 1 := hv_inj (sub_eq_zero.mp h0)
        have hres : (⟨t % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = -1 := by
          have := congrArg (i₀ - ·) h1; simpa [sub_sub_cancel] using this
        rw [hres]; apply Fin.ext
        have hnz1 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; rw [fin_val_one' (by omega)] at hv; simp at hv
        change ((-1 : Fin n).val) = (n - 1) % n
        rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hnz1,
          fin_val_one' (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp only [hd, ite_true] at h0
        have h1 : i₀ + 1 + ⟨t % n, Nat.mod_lt _ (by omega)⟩ = i₀ := hv_inj (sub_eq_zero.mp h0)
        have hres : (⟨t % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = -1 := by
          have := congrArg (· - i₀ - 1) h1; simpa [add_assoc] using this
        rw [hres]; apply Fin.ext
        have hnz1 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; rw [fin_val_one' (by omega)] at hv; simp at hv
        change ((-1 : Fin n).val) = (n - 1) % n
        rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hnz1,
          fin_val_one' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv1 := congrArg Fin.val h0'
    dsimp at hv1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv1
    omega
  have hseq_ne_start : ∀ t, 1 ≤ t → t ≤ n - 2 → seq t ≠ seq 0 :=
    fun t ht1 ht2 h ↦ hseq_inj 0 t (by omega) (by omega) h.symm
  have hvis_seq : ∀ t, 1 ≤ t → t ≤ n - 2 →
      (((List.replicate n false).set 0 true).set ((l₀ + 1) % n) true).getD (seq t).val true =
        false := by
    intro t ht1 ht2
    have hlt_rep : (0 : ℕ) < (List.replicate n false).length := by simp; omega
    have hlt_set : (l₀ + 1) % n < ((List.replicate n false).set 0 true).length := by
      rw [List.length_set, List.length_replicate]; exact Nat.mod_lt _ (by omega)
    have hne_l0 : (seq t).val ≠ (l₀ + 1) % n := fun hv ↦ by
      have := hseq_ne_start t ht1 ht2; rw [hseq0] at this; exact this (Fin.ext hv)
    have hne_0 : (seq t).val ≠ 0 := fun hv ↦ hseq_pos t ht2 (Fin.ext hv)
    rw [getD_set_bool_eq hlt_set, ite_eq_right_iff.mpr fun hv ↦ absurd hv hne_l0]
    rw [getD_set_bool_eq hlt_rep, ite_eq_right_iff.mpr fun hv ↦ absurd hv hne_0]
    simp [List.getD_eq_getElem?_getD, (seq t).isLt]
  have haux := hasHamCycleAux_sound_zero (n - 2) seq (vec.set l₀ (vec.getD l₀ 0 - 1))
    (((List.replicate n false).set 0 true).set ((l₀ + 1) % n) true)
    (by simp [hlen]) (by simp) (fun t ht1 ht2 ↦ hvis_seq t ht1 ht2)
    (fun a b hab hb ↦ hseq_inj a b hab hb) (hseq_pos (n - 2) le_rfl) ?_
  · dsimp [hasHamCycleShifted]
    have hm_eq : n - 1 = n - 2 + 1 := by omega
    rw [hm_eq]
    simpa [l₀, hseq0] using haux
  · intro l
    rw [getD_set_eq (by rw [hlen]; exact hl0_lt)]
    let φ : Fin (n - 2) → Fin n := fun j ↦
      if dir then i₀ + 1 + ⟨j.val, by omega⟩ else i₀ - ⟨j.val + 1, by omega⟩
    have hφ_inj : Function.Injective φ := fun a b hab ↦ Fin.ext <| by
      dsimp [φ] at hab
      cases hd : dir
      · simp only [hd, Bool.false_eq_true, ite_false] at hab
        have h1 := congrArg Fin.val (sub_right_inj.mp hab)
        have ha : (⟨a.val + 1, by omega⟩ : Fin n).val = a.val + 1 := rfl
        have hb : (⟨b.val + 1, by omega⟩ : Fin n).val = b.val + 1 := rfl
        rw [ha, hb] at h1; omega
      · simp only [hd, ite_true] at hab
        have h1 := congrArg Fin.val (add_left_cancel hab)
        have ha : (⟨a.val, by omega⟩ : Fin n).val = a.val := rfl
        have hb : (⟨b.val, by omega⟩ : Fin n).val = b.val := rfl
        rw [ha, hb] at h1; exact h1
    let endIdx : Fin n :=
      if dir then i₀ + 1 + ⟨n - 2, by omega⟩ else i₀ - ⟨n - 1, by omega⟩
    have hend_not_range : endIdx ∉ Set.range φ := by
      rintro ⟨j, hj⟩
      dsimp [endIdx, φ] at hj
      cases hd : dir
      · simp only [hd, Bool.false_eq_true, ite_false] at hj
        have h1 := congrArg Fin.val (sub_right_inj.mp hj)
        have hjv : (⟨j.val + 1, by omega⟩ : Fin n).val = j.val + 1 := rfl
        have hnv : (⟨n - 1, by omega⟩ : Fin n).val = n - 1 := rfl
        rw [hjv, hnv] at h1; omega
      · simp only [hd, ite_true] at hj
        have h1 := congrArg Fin.val (add_left_cancel hj)
        have hjv : (⟨j.val, by omega⟩ : Fin n).val = j.val := rfl
        have hnv : (⟨n - 2, by omega⟩ : Fin n).val = n - 2 := rfl
        rw [hjv, hnv] at h1; omega
    have hstart_not_range : i₀ ∉ Set.range φ := by
      rintro ⟨j, hj⟩
      dsimp [φ] at hj
      cases hd : dir
      · simp only [hd, Bool.false_eq_true, ite_false] at hj
        have h1 : (⟨j.val + 1, by omega⟩ : Fin n) = 0 := by
          have := congrArg (i₀ - ·) hj
          simp [sub_sub_cancel] at this
        have h2 := congrArg Fin.val h1; dsimp at h2; omega
      · simp only [hd, ite_true] at hj
        have h1 : (⟨j.val, by omega⟩ : Fin n) = -1 := by
          have := congrArg (· - i₀ - 1) hj; simpa [add_assoc] using this
        have hnz1 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; rw [fin_val_one' (by omega)] at hv; simp at hv
        have h2 := congrArg Fin.val h1
        rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hnz1,
          fin_val_one' (by omega)] at h2
        dsimp at h2; omega
    have hstart_ne_end : i₀ ≠ endIdx := by
      intro h; dsimp [endIdx] at h
      cases hd : dir
      · simp only [hd, Bool.false_eq_true, ite_false] at h
        have h1 : (⟨n - 1, by omega⟩ : Fin n) = 0 := by
          have := congrArg (i₀ - ·) h
          have heq : i₀ - (i₀ - (⟨n - 1, by omega⟩ : Fin n)) = ⟨n - 1, by omega⟩ :=
            sub_sub_cancel i₀ _
          rw [← heq, ← this, sub_self]
        have h2 := congrArg Fin.val h1; dsimp at h2; omega
      · simp only [hd, ite_true] at h
        have h1 : (⟨n - 2, by omega⟩ : Fin n) = -1 := by
          have := congrArg (· - i₀ - 1) h.symm; simpa [add_assoc] using this
        have hnz1 : (1 : Fin n) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h; rw [fin_val_one' (by omega)] at hv; simp at hv
        have h2 := congrArg Fin.val h1
        rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hnz1,
          fin_val_one' (by omega)] at h2
        dsimp at h2; omega
    have hcd_φ : ∀ j : Fin (n - 2),
        cycleDist n (seq j.val) (seq (j.val + 1)) = cycleDist n (v (φ j)) (v (φ j + 1)) := by
      intro j
      dsimp [seq, φ]
      cases hd : dir
      · simp only [Bool.false_eq_true, ite_false]
        have h1 : (⟨j.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1, by omega⟩ - 1 := by
          apply Fin.ext
          rw [Fin.sub_def, fin_val_one' (by omega)]
          have hlt_j : j.val < n := by omega
          have hsub : n - 1 + (j.val + 1) = n + j.val := by omega
          dsimp
          rw [Nat.mod_eq_of_lt hlt_j, hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_j]
        have h2 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h1, h2]
        have hadd1 : i₀ - (⟨j.val + 1, by omega⟩ - 1) = i₀ - ⟨j.val + 1, by omega⟩ + 1 := by abel
        rw [hadd1, cycleDist_def, cycleDist_def]
        have he1 : (v (i₀ - ⟨j.val + 1, by omega⟩) - v (i₀ + 1)) -
            (v (i₀ - ⟨j.val + 1, by omega⟩ + 1) - v (i₀ + 1)) =
            v (i₀ - ⟨j.val + 1, by omega⟩) - v (i₀ - ⟨j.val + 1, by omega⟩ + 1) := by abel
        have he2 : (v (i₀ - ⟨j.val + 1, by omega⟩ + 1) - v (i₀ + 1)) -
            (v (i₀ - ⟨j.val + 1, by omega⟩) - v (i₀ + 1)) =
            v (i₀ - ⟨j.val + 1, by omega⟩ + 1) - v (i₀ - ⟨j.val + 1, by omega⟩) := by abel
        rw [he1, he2, Nat.min_comm]
      · simp only [ite_true]
        have h1 : (⟨j.val % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h2 : (⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val, by omega⟩ + 1 := by
          apply Fin.ext
          dsimp
          rw [Fin.val_add, fin_val_one' (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]
        have hsub_eq : (v (i₀ + 1 + (⟨j.val, by omega⟩ + 1)) - v i₀) -
            (v (i₀ + 1 + ⟨j.val, by omega⟩) - v i₀) =
            v (i₀ + 1 + ⟨j.val, by omega⟩ + 1) - v (i₀ + 1 + ⟨j.val, by omega⟩) := by abel
        rw [cycleDist_def, cycleDist_def, hsub_eq, show (v (i₀ + 1 + ⟨j.val, by omega⟩) - v i₀) -
            (v (i₀ + 1 + (⟨j.val, by omega⟩ + 1)) - v i₀) =
            v (i₀ + 1 + ⟨j.val, by omega⟩) - v (i₀ + 1 + ⟨j.val, by omega⟩ + 1) by abel,
          Nat.min_comm, add_assoc i₀ 1 ⟨j.val, by omega⟩]
    have hcd_end : cycleDist n (seq (n - 2)) 0 = cycleDist n (v endIdx) (v (endIdx + 1)) := by
      dsimp [seq, endIdx]
      cases hd : dir
      · simp only [Bool.false_eq_true, ite_false]
        have hnm1 : (⟨n - 1, by omega⟩ : Fin n) = -1 := by
          apply Fin.ext
          have hnz1 : (1 : Fin n) ≠ 0 := fun h ↦ by
            have hv := congrArg Fin.val h; rw [fin_val_one' (by omega)] at hv; simp at hv
          dsimp
          rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hnz1, fin_val_one' (by omega)]
        have hnm2 : (⟨(n - 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = -2 := by
          apply Fin.ext
          have h2v : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
          have h2n : (2 : Fin n) ≠ 0 := fun h ↦ by
            have hv := congrArg Fin.val h; rw [h2v] at hv; simp at hv
          dsimp
          rw [Nat.mod_eq_of_lt (by omega), Fin.val_neg,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2n, h2v]
        have h1 : i₀ - (⟨(n - 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ + 2 := by
          rw [hnm2]; abel
        have h2 : i₀ - (⟨n - 1, by omega⟩ : Fin n) = i₀ + 1 := by rw [hnm1]; abel
        have h3 : i₀ + 1 + 1 = i₀ + 2 := by
          have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
            rw [Fin.val_add, fin_val_one' (by omega), Nat.mod_eq_of_lt (by omega)]
            exact (Nat.mod_eq_of_lt (by omega)).symm)
          rw [add_assoc, h11]
        rw [h1, h2, h3, cycleDist_def, cycleDist_def, sub_zero, zero_sub, neg_sub, Nat.min_comm]
      · simp only [ite_true]
        have h1 : (⟨(n - 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h2 : i₀ + 1 + ⟨n - 2, by omega⟩ + 1 = i₀ := by
          have : (⟨n - 2, by omega⟩ : Fin n) + 1 + 1 = 0 := Fin.ext (by
            rw [Fin.val_add, Fin.val_add, fin_val_one' (by omega),
              Nat.mod_eq_of_lt (show n - 2 + 1 < n by omega)]
            have hsum_n : n - 2 + 1 + 1 = n := by omega
            rw [hsum_n, Nat.mod_self]; rfl)
          calc i₀ + 1 + ⟨n - 2, by omega⟩ + 1 = i₀ + (⟨n - 2, by omega⟩ + 1 + 1) := by abel
            _ = i₀ := by rw [this, add_zero]
        rw [h1, h2, cycleDist_def, cycleDist_def, sub_zero, zero_sub, neg_sub]
    let S := (Finset.univ.filter fun j : Fin (n - 2) ↦
        cycleDist n (seq j.val) (seq (j.val + 1)) = l.val + 1).image φ
    let T := Finset.univ.filter fun i : Fin n ↦ cycleDist n (v i) (v (i + 1)) = l.val + 1
    have hST : S ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by rw [← hcd_φ j, hj.2]⟩
    have hcardS : S.card = (Finset.univ.filter fun j : Fin (n - 2) ↦
        cycleDist n (seq j.val) (seq (j.val + 1)) = l.val + 1).card :=
      Finset.card_image_of_injective _ hφ_inj
    have hT_card : T.card = vec.getD l.val 0 := hv_card l
    by_cases hll0 : l.val = l₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hll0 h]
      rw [hll0] at hT_card
      have hi0T : i₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hll0 ▸ hi₀⟩
      have hi0notS : i₀ ∉ S := fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
        exact hstart_not_range ⟨j, hj⟩
      by_cases hend : cycleDist n (seq (n - 2)) 0 = l.val + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hend h]
        have hendT : endIdx ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hcd_end, hend]⟩
        have hendnotS : endIdx ∉ S := fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
          exact hend_not_range ⟨j, hj⟩
        have hsub : insert endIdx (insert i₀ S) ⊆ T := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hendT
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hi0T
            · exact hST hx
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hstart_ne_end.symm, hendnotS]),
          Finset.card_insert_of_notMem hi0notS, hcardS, hT_card] at hc
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hend]
        have hsub : insert i₀ S ⊆ T := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hi0T
          · exact hST hx
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hi0notS, hcardS, hT_card] at hc
        omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hll0]
      by_cases hend : cycleDist n (seq (n - 2)) 0 = l.val + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hend h]
        have hendT : endIdx ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hcd_end, hend]⟩
        have hendnotS : endIdx ∉ S := fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
          exact hend_not_range ⟨j, hj⟩
        have hsub : insert endIdx S ⊆ T := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hendT
          · exact hST hx
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hendnotS, hcardS, hT_card] at hc
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hend]
        have hc := Finset.card_le_card hST
        rw [hcardS, hT_card] at hc
        omega

/-- If `hasHamCycleShifted n vec = false`, `3 ≤ n`, and `vec.length = n / 2`, then
`natListToRealVec (n / 2) vec ∉ elCycleGenerators n`. -/
theorem not_mem_elCycleGenerators_of_hasHamCycleShifted_false {n : ℕ} (hn : 3 ≤ n) (vec : List ℕ)
    (hlen : vec.length = n / 2) (hfalse : hasHamCycleShifted n vec = false) :
    natListToRealVec (n / 2) vec ∉ elCycleGenerators n := by
  intro hx
  have ht := hasHamCycleShifted_of_mem_elCycleGenerators hn vec hlen hx
  rw [ht] at hfalse
  cases hfalse

private lemma foldl_add_getD (vec : List ℕ) (l : List ℕ) (acc : ℕ) :
    l.foldl (fun a i ↦ a + vec.getD i 0) acc = acc + (l.map (vec.getD · 0)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private lemma filter_sum_eq_finset {n : ℕ} (vec : List ℕ) (p : ℕ → Bool) :
    ((List.range (n / 2)).filter p |>.map (vec.getD · 0)).sum =
      ∑ i : Fin (n / 2) with p i.val = true, vec.getD i.val 0 := by
  have hlist : ∀ l : List ℕ, ((l.filter p).map (vec.getD · 0)).sum =
      (l.map fun i ↦ if p i then vec.getD i 0 else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.filter_cons]
      by_cases hp : p a = true
      · simp only [hp, ite_true, List.map_cons, List.sum_cons]; omega
      · simp only [hp, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, zero_add]
        exact ih
  rw [hlist, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (f := fun i ↦ if p i then vec.getD i 0 else 0)]
  induction (n / 2) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma passesDivAndParity_of_mem_elCycleGenerators {n : ℕ} (_hn : 3 ≤ n)
    (divs vec : List ℕ) (hdivs : ∀ q ∈ divs, 2 ≤ q ∧ q ∣ n)
    (hx : natListToRealVec (n / 2) vec ∈ elCycleGenerators n) :
    passesDivAndParity n divs vec = true := by
  dsimp [passesDivAndParity]
  rw [Bool.and_eq_true, List.all_eq_true]
  obtain ⟨hnn, hsum⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hx
  constructor
  · intro q hq
    obtain ⟨hq_pos, hqdvd⟩ := hdivs q hq
    rw [foldl_add_getD, Nat.zero_add, filter_sum_eq_finset, decide_eq_true_eq]
    have hle := sum_dvd_le_of_mem_edgeLengthPolytope hq_pos hqdvd
      (elCycleGenerators_subset_edgeLengthPolytope n hx)
    have hfilt : (∑ i : Fin (n / 2) with ((i.val + 1) % q == 0) = true,
        ((vec.getD i.val 0 : ℕ) : ℝ)) =
        (∑ i : Fin (n / 2) with q ∣ i.val + 1, natListToRealVec (n / 2) vec i) := by
      refine Finset.sum_congr (by ext i; simp [Nat.dvd_iff_mod_eq_zero]) fun i _ ↦ rfl
    rw [← hfilt, ← Nat.cast_sum (R := ℝ)] at hle
    exact Nat.cast_le.mp hle
  · by_cases hev : (n % 2 == 0) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      rw [foldl_add_getD, Nat.zero_add, filter_sum_eq_finset, beq_iff_eq]
      have hn_even : Even n := Nat.even_iff.mpr (beq_iff_eq.mp hev)
      obtain ⟨m, hm⟩ := even_sum_odd_lengths_of_mem_elCycleGenerators hn_even hx
      have hcast :
          ((∑ i : Fin (n / 2) with ((i.val + 1) % 2 == 1) = true, vec.getD i.val 0 : ℕ) : ℝ) =
            2 * (m : ℝ) := by
        simp_rw [natListToRealVec_apply] at hm
        simpa [beq_iff_eq] using hm
      have hnat : (∑ i : Fin (n / 2) with ((i.val + 1) % 2 == 1) = true, vec.getD i.val 0) =
          2 * m := by
        exact_mod_cast hcast
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]

private lemma collectViolatorsAux_sound {n : ℕ} (divs : List ℕ) :
    ∀ (wRest : List ℕ) (remSum remW : ℕ) (acc vecTail : List ℕ),
      wRest ≠ [] →
      wRest.length = vecTail.length →
      vecTail.sum = remSum →
      (List.zipWith (· * ·) wRest vecTail).sum ≤ remW →
      (∀ wi ∈ wRest.dropLast, 0 < wi) →
      passesDivAndParity n divs (acc.reverse ++ vecTail) = true →
      acc.reverse ++ vecTail ∈ collectViolatorsAux n divs remSum remW acc wRest := by
  intro wRest
  induction wRest with
  | nil =>
    intro _ _ _ _ hne
    exact False.elim (hne rfl)
  | cons wi rest ih =>
    intro remSum remW acc vecTail _ hlen hsum hdot hwpos hpass
    cases vecTail with
    | nil => simp at hlen
    | cons v vs =>
      cases rest with
      | nil =>
        cases vs with
        | nil =>
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
          subst hsum
          simp [collectViolatorsAux, hpass]
        | cons => simp at hlen
      | cons w2 rest2 =>
        have hdrop : (wi :: w2 :: rest2).dropLast = wi :: (w2 :: rest2).dropLast :=
          List.dropLast_cons_of_ne_nil (by simp)
        have hwi_pos : 0 < wi := hwpos wi (hdrop ▸ List.mem_cons_self)
        have hwi_ne : (wi == 0) = false := beq_false_of_ne hwi_pos.ne'
        dsimp [collectViolatorsAux]
        rw [ite_eq_right_iff.mpr fun h ↦ by simp [h] at hwi_ne, List.mem_flatMap]
        have hv_le_sum : v ≤ remSum := by simp only [List.sum_cons] at hsum; omega
        have hdot' : wi * v + (List.zipWith (· * ·) (w2 :: rest2) vs).sum ≤ remW := by
          simpa [List.zipWith_cons_cons] using hdot
        have hv_le_div : v ≤ remW / wi :=
          (Nat.le_div_iff_mul_le hwi_pos).mpr (by rw [mul_comm]; omega)
        refine ⟨v, List.mem_range.mpr (Nat.lt_succ_of_le (le_min hv_le_sum hv_le_div)), ?_⟩
        have hrec := ih (remSum - v) (remW - wi * v) (v :: acc) vs (by simp)
          (by simpa using hlen) (by simp only [List.sum_cons] at hsum; omega) (by omega)
          (fun w hw ↦ hwpos w (hdrop ▸ List.mem_cons_of_mem _ hw))
          (by simpa [List.reverse_cons, List.append_assoc] using hpass)
        simpa [List.reverse_cons, List.append_assoc] using hrec

private lemma nat_zipWith_eq_fin_sum {d : ℕ} (w vec : List ℕ) (hw : w.length = d)
    (hv : vec.length = d) :
    (List.zipWith (· * ·) w vec).sum = ∑ i : Fin d, w.getD i.val 0 * vec.getD i.val 0 := by
  induction d generalizing w vec with
  | zero =>
    cases w <;> cases vec <;> simp at hw hv ⊢
  | succ d ih =>
    cases w with
    | nil => simp at hw
    | cons a as =>
      cases vec with
      | nil => simp at hv
      | cons b bs =>
        simp only [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ]
        rw [ih as bs (by simpa using hw) (by simpa using hv)]
        rfl

/-- Soundness of branch-and-bound violator enumeration: to prove `b ≤ ∑ i, w i * x i` on `EL(n)`
(`3 ≤ n`, weights `w` positive on `w.dropLast`), it suffices to prove that every admissible vector
returned by `collectViolators n divs w b` is not in `elCycleGenerators n`. -/
theorem forall_sum_mul_ge_of_forbidden {n : ℕ} (hn : 3 ≤ n) (divs w : List ℕ) (b : ℕ)
    (hdivs : ∀ q ∈ divs, 2 ≤ q ∧ q ∣ n)
    (hw_len : w.length = n / 2)
    (hw_pos : ∀ wi ∈ w.dropLast, 0 < wi)
    (hforb : ∀ v ∈ collectViolators n divs w b,
      natListToRealVec (n / 2) v ∉ elCycleGenerators n) :
    ∀ x ∈ edgeLengthPolytope n,
      (b : ℝ) ≤ ∑ i : Fin (n / 2), (w.getD i.val 0 : ℝ) * x i := by
  by_cases hb0 : b = 0
  · subst hb0
    intro x hx
    obtain ⟨hnn, _⟩ := nonneg_and_sum_eq_of_mem_edgeLengthPolytope hx
    rw [Nat.cast_zero]
    exact Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (n / 2)))) fun i _ ↦
      mul_nonneg (Nat.cast_nonneg (w.getD i.val 0)) (hnn i)
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    have hgen : ∀ y ∈ elCycleGenerators n,
        (b : ℝ) ≤ ∑ i : Fin (n / 2), (w.getD i.val 0 : ℝ) * y i := by
      intro y hy
      by_contra hlt
      push Not at hlt
      let _ : NeZero n := ⟨by omega⟩
      rcases mem_elCycleGenerators_iff.mp hy with ⟨u, p, hp, rfl⟩
      let vec : List ℕ := List.ofFn fun i : Fin (n / 2) ↦ p.edgeLengthVec i
      have hvec_len : vec.length = n / 2 := List.length_ofFn
      have hvec_nat : natListToRealVec (n / 2) vec = fun i ↦ (p.edgeLengthVec i : ℝ) := by
        ext i; rw [natListToRealVec_apply, getD_of_length_eq _ (by simp [vec]), List.getElem_ofFn]
      have hy' : natListToRealVec (n / 2) vec ∈ elCycleGenerators n := by rwa [hvec_nat]
      have hpass := passesDivAndParity_of_mem_elCycleGenerators hn divs vec hdivs hy'
      obtain ⟨_, hsum_real⟩ := nonneg_and_sum_eq_of_mem_elCycleGenerators hy'
      have hsum_vec : vec.sum = n := by
        have hs1 : (∑ i : Fin (n / 2), vec.getD i.val 0) = vec.sum := by
          dsimp [vec]
          rw [List.sum_ofFn]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [getD_of_length_eq _ (by simp), List.getElem_ofFn]
        have hs2 : ((∑ i : Fin (n / 2), vec.getD i.val 0 : ℕ) : ℝ) = n := by
          simp_rw [natListToRealVec_apply] at hsum_real
          rw [Nat.cast_sum]; exact hsum_real
        rw [← hs1]; exact_mod_cast hs2
      have hdot_lt : (List.zipWith (· * ·) w vec).sum < b := by
        rw [nat_zipWith_eq_fin_sum w vec hw_len hvec_len]
        have hlt_vec : ∑ i : Fin (n / 2), (w.getD i.val 0 : ℝ) * (vec.getD i.val 0 : ℝ) <
            (b : ℝ) := by
          have hve : ∀ i : Fin (n / 2), (vec.getD i.val 0 : ℝ) = (p.edgeLengthVec i : ℝ) :=
            fun i ↦ congrFun hvec_nat i
          simp_rw [hve]; exact hlt
        have hlt' : ((∑ i : Fin (n / 2), w.getD i.val 0 * vec.getD i.val 0 : ℕ) : ℝ) < (b : ℝ) := by
          push_cast; exact hlt_vec
        exact_mod_cast hlt'
      have hw_ne : w ≠ [] := by
        intro hw0; subst hw0; simp at hw_len; omega
      have hmem_aux : [] ++ vec ∈ collectViolatorsAux n divs n (b - 1) [] w :=
        collectViolatorsAux_sound divs w n (b - 1) [] vec hw_ne
          (hw_len.trans hvec_len.symm) hsum_vec (by omega) hw_pos (by simpa using hpass)
      have hmem : vec ∈ collectViolators n divs w b := by
        dsimp [collectViolators]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (beq_iff_eq.mp h) hb0]
        simpa using hmem_aux
      exact hforb vec hmem hy'
    let L : (Fin (n / 2) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i : Fin (n / 2), (w.getD i.val 0 : ℝ) * x i
        map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring }
    intro x hx
    rw [edgeLengthPolytope_eq_convexHull] at hx
    have hL : ∀ z ∈ elCycleGenerators n, (b : ℝ) ≤ L z := hgen
    have hconv : Convex ℝ { z | (b : ℝ) ≤ L z } := convex_halfSpace_ge L.isLinear (b : ℝ)
    have hc : convexHull ℝ (elCycleGenerators n) ⊆ { z | (b : ℝ) ≤ L z } :=
      convexHull_min hL hconv
    exact hc hx

end ViolatorProofs

end Papers.arxiv_2506_10758
