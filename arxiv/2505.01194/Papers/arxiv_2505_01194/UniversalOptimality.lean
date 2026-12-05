module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.KirkpatrickSeidel

/-!
# Witness-to-Downdraft Injection and Universal Optimality (`arXiv:2505.01194`, Section 5)

Formalization of Section 5 of `arXiv:2505.01194`: the injective encoding of valid inputs
$\mathbb{I}_W$ into ordered downdrafts, corner assignments, and hull lists (`main.tex:676-770`),
Corollary `cor:vmax_bound` (`main.tex:775-780`), and the Main Theorem (`\main`,
`main.tex:320-322`, `main.tex:786-810`) proving universal optimality of
Kirkpatrick–McQueen–Seidel among all comparison-based convex-hull algorithms.

## Main definitions

* `Papers.arxiv_2505_01194.CornerAssignment`: choice of one witness triangle corner per array
  slot (`main.tex:706-711`).

## Main results

* `Papers.arxiv_2505_01194.card_cornerAssignment_le`: `|CornerAssignment W| ≤ 3 ^ n`.
* `Papers.arxiv_2505_01194.exists_injective_validInputs` (Section 5 Lemma,
  `main.tex:676-770`): injective map from `validInputs P W` into
  `OrderedDowndraft P (hullVertices P) lt × CornerAssignment W × hullLists P`.
* `Papers.arxiv_2505_01194.vMax_le_card_orderedDowndraft_mul` (Corollary `cor:vmax_bound`,
  `main.tex:775-780`): `vMax P ≤ |OD(P, Qpos, Qneg)| * 3 ^ n * n ^ k`.
* `Papers.arxiv_2505_01194.kms_universally_optimal` (Main Theorem `\main`, `main.tex:320-322`):
  Kirkpatrick–McQueen–Seidel is universally optimal among all correct comparison-based algorithms.
* `Papers.arxiv_2505_01194.kms_universally_optimal_multilinear`: immediate specialization to
  witness-certifying multilinear algorithms.
-/

public section

namespace Papers.arxiv_2505_01194

/-! ### Corner Assignments (`main.tex:706-711`) -/

/-- A corner assignment for a fixed witness list `W : WitnessList n` selects, for each array
slot `i : Fin n`, one of the three integer components of `W i` (`main.tex:706-711`). -/
@[ext]
structure CornerAssignment {n : ℕ} (W : WitnessList n) where
  /-- Assigned witness corner index at each array slot `i`. -/
  toFun : Fin n → ℤ
  /-- Each assigned value is one of the three coordinates of `W i`. -/
  mem : ∀ i : Fin n, toFun i = (W i).1 ∨ toFun i = (W i).2.1 ∨ toFun i = (W i).2.2

/-- Surjection from `Fin n → Fin 3` onto `CornerAssignment W` selecting the `0`-th, `1`-st,
or `2`-nd component of `W i` at each slot `i`. -/
def cornerMap {n : ℕ} (W : WitnessList n) (g : Fin n → Fin 3) : CornerAssignment W where
  toFun i := match g i with
    | ⟨0, _⟩ => (W i).1
    | ⟨1, _⟩ => (W i).2.1
    | ⟨2, _⟩ => (W i).2.2
  mem i := by
    rcases hg : g i with ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · left; simp
    · right; left; simp
    · right; right; simp
    · omega

/-- `cornerMap W` is surjective onto `CornerAssignment W`. -/
theorem cornerMap_surjective {n : ℕ} (W : WitnessList n) :
    Function.Surjective (cornerMap W) := by
  classical
  rintro ⟨C, hC⟩
  let g : Fin n → Fin 3 := fun i ↦
    if C i = (W i).1 then ⟨0, by omega⟩
    else if C i = (W i).2.1 then ⟨1, by omega⟩
    else ⟨2, by omega⟩
  refine ⟨g, CornerAssignment.ext (funext fun i ↦ ?_)⟩
  dsimp only [cornerMap, g]
  by_cases h1 : C i = (W i).1
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : C i = (W i).2.1
    · have h21 : (W i).2.1 ≠ (W i).1 := fun h ↦ h1 (h2.trans h)
      simp only [h2, h21, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      rcases hC i with hc | hc | hc
      · exact absurd hc h1
      · exact absurd hc h2
      · exact hc.symm

/-- `CornerAssignment W` is finite (quotient of `Fin n → Fin 3`). -/
noncomputable instance instFintypeCornerAssignment {n : ℕ} (W : WitnessList n) :
    Fintype (CornerAssignment W) := by
  classical
  have : Finite (CornerAssignment W) := Finite.of_surjective (cornerMap W) (cornerMap_surjective W)
  exact Fintype.ofFinite _

/-- There are at most `3 ^ n` corner assignments for any `W : WitnessList n`. -/
theorem card_cornerAssignment_le {n : ℕ} (W : WitnessList n) :
    Fintype.card (CornerAssignment W) ≤ 3 ^ n := by
  have hle := Fintype.card_le_of_surjective (cornerMap W) (cornerMap_surjective W)
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-! ### Section 5 Injection Lemma (`main.tex:676-770`) -/

private lemma exists_lt_maximal {α : Type*} {lt : α → α → Prop}
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    {D : Finset α} (hD : D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D, ¬ lt p q := by
  classical
  generalize hm : D.card = m
  induction m using Nat.strongRecOn generalizing D with
  | ind m ih =>
    rcases hD with ⟨a, ha⟩
    let above := D.filter (fun q ↦ lt a q)
    by_cases hab : above.Nonempty
    · have hsub : above ⊆ D.erase a := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqD, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hirr a (h ▸ hlt), hqD⟩
      have hcard_lt : above.card < m := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_lt_of_mem ha
        omega
      obtain ⟨p, hp_ab, hp_max⟩ := ih above.card hcard_lt hab rfl
      rcases Finset.mem_filter.mp hp_ab with ⟨hpD, hap⟩
      refine ⟨p, hpD, fun q hqD hpq ↦ ?_⟩
      exact hp_max q (Finset.mem_filter.mpr ⟨hqD, htrans a p q hap hpq⟩) hpq
    · refine ⟨a, ha, fun q hqD haq ↦ ?_⟩
      exact hab ⟨q, Finset.mem_filter.mpr ⟨hqD, haq⟩⟩

private lemma idx_eq_of_canonicalHullList_eq {P : Finset Point2D} {I₁ I₂ : InputArray P}
    (hH : canonicalHullList I₁ = canonicalHullList I₂) {p : Point2D} (hpH : p ∈ hullVertices P) :
    I₁.symm ⟨p, hullVertices_subset P hpH⟩ = I₂.symm ⟨p, hullVertices_subset P hpH⟩ := by
  have hp_can : p ∈ canonicalHullOrder P := mem_canonicalHullOrder_iff.mpr hpH
  have h1 : (canonicalHullList I₁).map I₁.toPointArray = canonicalHullOrder P :=
    isHullList_iff.mp (isHullList_canonicalHullList I₁)
  have h2 : (canonicalHullList I₂).map I₂.toPointArray = canonicalHullOrder P :=
    isHullList_iff.mp (isHullList_canonicalHullList I₂)
  let pos := (canonicalHullOrder P).idxOf p
  have hpos_lt : pos < (canonicalHullOrder P).length := List.idxOf_lt_length_iff.mpr hp_can
  have hget : (canonicalHullOrder P)[pos]'hpos_lt = p := List.getElem_idxOf hpos_lt
  have hlen1 : pos < (canonicalHullList I₁).length := by
    have := congrArg List.length h1; rw [List.length_map] at this; omega
  have hlen2 : pos < (canonicalHullList I₂).length := by
    have := congrArg List.length h2; rw [List.length_map] at this; omega
  have hval1 : I₁.toPointArray ((canonicalHullList I₁)[pos]'hlen1) = p := by
    have hmap := congrArg (fun l ↦ l[pos]?) h1
    rw [List.getElem?_map, List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hpos_lt,
      Option.map_some, hget] at hmap
    exact Option.some.inj hmap
  have hval2 : I₂.toPointArray ((canonicalHullList I₂)[pos]'hlen2) = p := by
    have hmap := congrArg (fun l ↦ l[pos]?) h2
    rw [List.getElem?_map, List.getElem?_eq_getElem hlen2, List.getElem?_eq_getElem hpos_lt,
      Option.map_some, hget] at hmap
    exact Option.some.inj hmap
  have hidx_eq : (canonicalHullList I₁)[pos]'hlen1 = (canonicalHullList I₂)[pos]'hlen2 := by
    simp [hH]
  have heq1 : I₁.symm ⟨p, hullVertices_subset P hpH⟩ = (canonicalHullList I₁)[pos]'hlen1 := by
    apply I₁.injective
    apply Subtype.ext
    simpa [InputArray.toPointArray_eq_val] using hval1.symm
  have heq2 : I₂.symm ⟨p, hullVertices_subset P hpH⟩ = (canonicalHullList I₂)[pos]'hlen2 := by
    apply I₂.injective
    apply Subtype.ext
    simpa [InputArray.toPointArray_eq_val] using hval2.symm
  rw [heq1, heq2, hidx_eq]

private lemma mem_canonicalHullList_iff {P : Finset Point2D} (I : InputArray P) (i : Fin P.card) :
    i ∈ canonicalHullList I ↔ I.toPointArray i ∈ hullVertices P := by
  have h1 : (canonicalHullList I).map I.toPointArray = canonicalHullOrder P :=
    isHullList_iff.mp (isHullList_canonicalHullList I)
  constructor
  · intro hi
    have hm : I.toPointArray i ∈ canonicalHullOrder P := h1 ▸ List.mem_map_of_mem hi
    exact mem_canonicalHullOrder_iff.mp hm
  · intro hpH
    have hm : I.toPointArray i ∈ (canonicalHullList I).map I.toPointArray :=
      h1.symm ▸ mem_canonicalHullOrder_iff.mpr hpH
    rcases List.mem_map.mp hm with ⟨j, hj, hji⟩
    exact (I.toPointArray_injective hji) ▸ hj

private lemma orderedDowndraft_order_toList_eq {S H : Finset Point2D}
    {lt : Point2D → Point2D → Prop} {o₁ o₂ : OrderedDowndraft S H lt} (h : o₁ = o₂)
    (q : {q // q ∈ S}) : (o₁.order q).toList = (o₂.order q).toList := by
  subst h; rfl

/-- **Section 5 Injection Lemma (`main.tex:676-770`)**: for any strict partial order `lt` on `P`
satisfying witness ascension (every interior point's witness triangle contains a corner strictly
greater in `lt`), there is an explicit injection from `validInputs P W` into
`OrderedDowndraft P (hullVertices P) lt × CornerAssignment W × hullLists P`. -/
theorem exists_injective_validInputs {P : Finset Point2D} {lt : Point2D → Point2D → Prop}
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (hasc : ∀ p ∈ P \ hullVertices P, ∀ a b c, IsTriangleWitness P p a b c →
      lt p a ∨ lt p b ∨ lt p c)
    (W : WitnessList P.card) :
    ∃ Φ : {I : InputArray P // I ∈ validInputs P W} →
        OrderedDowndraft P (hullVertices P) lt ×
        CornerAssignment W ×
        {H : List (Fin P.card) // H ∈ hullLists P},
      Function.Injective Φ := by
  classical
  -- For each valid input I and non-hull index i, pick an ascending witness corner index.
  have hpick : ∀ (I : InputArray P), I ∈ validInputs P W → ∀ i : Fin P.card,
      I.toPointArray i ∉ hullVertices P →
      ∃ c : Fin P.card,
        ((c.val : ℤ) = (W i).1 ∨ (c.val : ℤ) = (W i).2.1 ∨ (c.val : ℤ) = (W i).2.2) ∧
        lt (I.toPointArray i) (I.toPointArray c) := by
    intro I hI i hi_not
    have hw : IsWitnessList P I.toPointArray W := (mem_validInputs_iff.mp hI)
    obtain ⟨a, b, c, hWi, htri⟩ := (isWitnessList_iff.mp hw i).2 hi_not
    have hi_sdiff : I.toPointArray i ∈ P \ hullVertices P :=
      Finset.mem_sdiff.mpr ⟨I.toPointArray_mem i, hi_not⟩
    rcases hasc (I.toPointArray i) hi_sdiff _ _ _ htri with ha | hb | hc
    · exact ⟨a, Or.inl (by simp [hWi]), ha⟩
    · exact ⟨b, Or.inr (Or.inl (by simp [hWi])), hb⟩
    · exact ⟨c, Or.inr (Or.inr (by simp [hWi])), hc⟩
  let cornerIdx : ∀ (I : InputArray P), I ∈ validInputs P W → (i : Fin P.card) →
      I.toPointArray i ∉ hullVertices P → Fin P.card :=
    fun I hI i hi ↦ (hpick I hI i hi).choose
  have hcorner_spec : ∀ (I : InputArray P) (hI : I ∈ validInputs P W) (i : Fin P.card)
      (hi : I.toPointArray i ∉ hullVertices P),
      let c := cornerIdx I hI i hi
      ((c.val : ℤ) = (W i).1 ∨ (c.val : ℤ) = (W i).2.1 ∨ (c.val : ℤ) = (W i).2.2) ∧
      lt (I.toPointArray i) (I.toPointArray c) :=
    fun I hI i hi ↦ (hpick I hI i hi).choose_spec
  -- Build the downdraft φ_I.
  let mkDowndraft : ∀ (I : InputArray P), I ∈ validInputs P W →
      Downdraft P (hullVertices P) lt := fun I hI ↦
    { toFun := fun u ↦
        let i := I.symm ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
        have hi_not : I.toPointArray i ∉ hullVertices P := by
          have hIi : I.toPointArray i = u.1 := by simp [i, InputArray.toPointArray_eq_val]
          rw [hIi]; exact (Finset.mem_sdiff.mp u.2).2
        let c := cornerIdx I hI i hi_not
        ⟨I.toPointArray c, I.toPointArray_mem c⟩
      lt_apply := fun u ↦ by
        let i := I.symm ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
        have hIi : I.toPointArray i = u.1 := by simp [i, InputArray.toPointArray_eq_val]
        have hi_not : I.toPointArray i ∉ hullVertices P := by
          rw [hIi]; exact (Finset.mem_sdiff.mp u.2).2
        have hlt := (hcorner_spec I hI i hi_not).2
        simpa [hIi] using hlt }
  -- Build the corner assignment C_I.
  let mkCorner : ∀ (I : InputArray P), I ∈ validInputs P W → CornerAssignment W := fun I hI ↦
    { toFun := fun i ↦
        if hi : I.toPointArray i ∉ hullVertices P then ((cornerIdx I hI i hi).val : ℤ)
        else (W i).1
      mem := fun i ↦ by
        by_cases hi : I.toPointArray i ∉ hullVertices P
        · simp only [hi]
          exact (hcorner_spec I hI i hi).1
        · simp only [hi, ↓reduceDIte, true_or] }
  -- Build the fiber ordering induced by the array order of I.
  let mkOrd : ∀ (I : InputArray P) (hI : I ∈ validInputs P W),
      OrderedDowndraft P (hullVertices P) lt := fun I hI ↦
    { downdraft := mkDowndraft I hI
      order := fun q ↦
        let fib := (mkDowndraft I hI).fiber q
        let idxList := (List.finRange P.card).filter (fun i ↦ decide (I.toPointArray i ∈ fib))
        { toList := idxList.map I.toPointArray
          nodup := ((List.nodup_finRange P.card).filter _).map I.toPointArray_injective
          mem_iff := fun p ↦ by
            simp only [idxList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hp
              have hpP : p ∈ P :=
                (Finset.mem_sdiff.mp ((Downdraft.mem_fiber_iff _ q).mp hp).1).1
              refine ⟨I.symm ⟨p, hpP⟩, ?_, by simp [InputArray.toPointArray_eq_val]⟩
              simpa [InputArray.toPointArray_eq_val] using hp } }
  let Φ : {I : InputArray P // I ∈ validInputs P W} →
      OrderedDowndraft P (hullVertices P) lt ×
      CornerAssignment W ×
      {H : List (Fin P.card) // H ∈ hullLists P} := fun ⟨I, hI⟩ ↦
    (mkOrd I hI, mkCorner I hI,
      ⟨canonicalHullList I, mem_hullLists_iff.mpr ⟨I, isHullList_canonicalHullList I⟩⟩)
  refine ⟨Φ, ?_⟩
  rintro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ hEq
  have hord_eq : mkOrd I₁ hI₁ = mkOrd I₂ hI₂ := congrArg Prod.fst hEq
  have hcor_eq : mkCorner I₁ hI₁ = mkCorner I₂ hI₂ := congrArg (fun x ↦ x.2.1) hEq
  have hH_eq : canonicalHullList I₁ = canonicalHullList I₂ :=
    congrArg Subtype.val (congrArg (fun x ↦ x.2.2) hEq)
  have hdd_eq : mkDowndraft I₁ hI₁ = mkDowndraft I₂ hI₂ :=
    congrArg OrderedDowndraft.downdraft hord_eq
  -- Linking equation: for non-hull i, C_I i = (I.symm (φ_I ⟨I i, _⟩)).val
  have hlink : ∀ (I : InputArray P) (hI : I ∈ validInputs P W) (i : Fin P.card)
      (hi : I.toPointArray i ∉ hullVertices P),
      (mkCorner I hI).toFun i =
        ((I.symm ((mkDowndraft I hI).toFun
          ⟨I.toPointArray i, Finset.mem_sdiff.mpr ⟨I.toPointArray_mem i, hi⟩⟩)).val : ℤ) := by
    intro I hI i hi
    simp only [mkCorner, mkDowndraft, dite_eq_left hi]
    have hsymm : I.symm ⟨I.toPointArray i, I.toPointArray_mem i⟩ = i := by
      apply I.injective; apply Subtype.ext; simp [InputArray.toPointArray_eq_val]
    have hval : ∀ j : Fin P.card, I.symm ⟨I.toPointArray j, I.toPointArray_mem j⟩ = j := fun j ↦ by
      apply I.injective; apply Subtype.ext; simp [InputArray.toPointArray_eq_val]
    have hcongr : ∀ {j₁ j₂ : Fin P.card} (hj₁ : I.toPointArray j₁ ∉ hullVertices P)
        (hj₂ : I.toPointArray j₂ ∉ hullVertices P), j₁ = j₂ →
        cornerIdx I hI j₁ hj₁ = cornerIdx I hI j₂ hj₂ := by
      intro j₁ j₂ hj₁ hj₂ h; subst h; rfl
    rw [hval, hcongr (by rw [hsymm]; exact hi) hi hsymm]
  -- Prove I₁ = I₂ by contradiction via lt-maximal disagreeing point p ∈ P!
  apply Subtype.ext
  by_contra hne
  let D : Finset Point2D :=
    P.filter (fun p ↦ ∀ hp : p ∈ P, I₁.symm ⟨p, hp⟩ ≠ I₂.symm ⟨p, hp⟩)
  have hD_ne : D.Nonempty := by
    have hex : ∃ i : Fin P.card, I₁ i ≠ I₂ i := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    let p := (I₁ i).1
    have hpP : p ∈ P := (I₁ i).2
    refine ⟨p, Finset.mem_filter.mpr ⟨hpP, fun hp' hEq_symm ↦ ?_⟩⟩
    have h1 : I₁.symm ⟨p, hp'⟩ = i := by
      apply I₁.injective; apply Subtype.ext; simp [p]
    rw [h1] at hEq_symm
    have h2 : I₂ i = ⟨p, hp'⟩ := by rw [hEq_symm]; exact Equiv.apply_symm_apply I₂ _
    exact hi (Subtype.ext (by simp [p, h2]))
  obtain ⟨p, hpD, hp_max⟩ := exists_lt_maximal hirr htrans hD_ne
  rcases Finset.mem_filter.mp hpD with ⟨hpP, hp_diff⟩
  have hp_notH : p ∉ hullVertices P := fun hpH ↦
    hp_diff hpP (idx_eq_of_canonicalHullList_eq hH_eq hpH)
  have hp_sdiff : p ∈ P \ hullVertices P := Finset.mem_sdiff.mpr ⟨hpP, hp_notH⟩
  let q : {x // x ∈ P} := (mkDowndraft I₁ hI₁).toFun ⟨p, hp_sdiff⟩
  have hp_lt_q : lt p q.1 := (mkDowndraft I₁ hI₁).lt_apply ⟨p, hp_sdiff⟩
  have hq_notD : q.1 ∉ D := fun hqD ↦ hp_max q.1 hqD hp_lt_q
  have hq_same : I₁.symm q = I₂.symm q := by
    by_contra hq_ne
    exact hq_notD (Finset.mem_filter.mpr ⟨q.2, fun _ ↦ hq_ne⟩)
  let idx_q : Fin P.card := I₁.symm q
  have hq_eq1 : I₁.symm q = idx_q := rfl
  have hq_eq2 : I₂.symm q = idx_q := hq_same.symm
  -- Fiber membership matches identical index predicate on both I₁ and I₂!
  let fib := (mkDowndraft I₁ hI₁).fiber q
  have hfib_eq : (mkDowndraft I₂ hI₂).fiber q = fib := congrArg (fun φ ↦ φ.fiber q) hdd_eq.symm
  have hpred1 : ∀ i : Fin P.card,
      I₁.toPointArray i ∈ fib ↔
        (i ∉ canonicalHullList I₁ ∧ (mkCorner I₁ hI₁).toFun i = idx_q.val) := by
    intro i
    rw [Downdraft.mem_fiber_iff _ q, mem_canonicalHullList_iff I₁ i]
    constructor
    · rintro ⟨hp_sd, hφi⟩
      have hi_not : I₁.toPointArray i ∉ hullVertices P := (Finset.mem_sdiff.mp hp_sd).2
      refine ⟨hi_not, ?_⟩
      rw [hlink I₁ hI₁ i hi_not, hφi, hq_eq1]
    · rintro ⟨hi_not, hCi⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨I₁.toPointArray_mem i, hi_not⟩, ?_⟩
      rw [hlink I₁ hI₁ i hi_not] at hCi
      have hval_eq : (I₁.symm ((mkDowndraft I₁ hI₁).toFun
          ⟨I₁.toPointArray i, Finset.mem_sdiff.mpr ⟨I₁.toPointArray_mem i, hi_not⟩⟩)).val =
          idx_q.val := Int.ofNat.inj hCi
      exact I₁.symm.injective (Fin.ext hval_eq)
  have hpred2 : ∀ i : Fin P.card,
      I₂.toPointArray i ∈ fib ↔
        (i ∉ canonicalHullList I₁ ∧ (mkCorner I₁ hI₁).toFun i = idx_q.val) := by
    intro i
    rw [← hfib_eq, Downdraft.mem_fiber_iff _ q, hH_eq, mem_canonicalHullList_iff I₂ i, hcor_eq]
    constructor
    · rintro ⟨hp_sd, hφi⟩
      have hi_not : I₂.toPointArray i ∉ hullVertices P := (Finset.mem_sdiff.mp hp_sd).2
      refine ⟨hi_not, ?_⟩
      rw [hlink I₂ hI₂ i hi_not, hφi, hq_eq2]
    · rintro ⟨hi_not, hCi⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨I₂.toPointArray_mem i, hi_not⟩, ?_⟩
      rw [hlink I₂ hI₂ i hi_not] at hCi
      have hval_eq : (I₂.symm ((mkDowndraft I₂ hI₂).toFun
          ⟨I₂.toPointArray i, Finset.mem_sdiff.mpr ⟨I₂.toPointArray_mem i, hi_not⟩⟩)).val =
          idx_q.val := Int.ofNat.inj hCi
      exact I₂.symm.injective (Fin.ext (hval_eq.trans (congrArg Fin.val hq_eq2.symm)))
  let idxList1 := (List.finRange P.card).filter (fun i ↦ decide (I₁.toPointArray i ∈ fib))
  let idxList2 := (List.finRange P.card).filter (fun i ↦ decide (I₂.toPointArray i ∈ fib))
  have hidxList_eq : idxList1 = idxList2 := by
    refine List.filter_congr fun i _ ↦ ?_
    simp only [hpred1 i, hpred2 i]
  have hmap_eq : idxList1.map I₁.toPointArray = idxList2.map I₂.toPointArray := by
    have htoList : ((mkOrd I₁ hI₁).order q).toList = ((mkOrd I₂ hI₂).order q).toList :=
      orderedDowndraft_order_toList_eq hord_eq q
    simpa only [mkOrd, idxList1, idxList2, hfib_eq] using htoList
  rw [← hidxList_eq] at hmap_eq
  have hp_fib : p ∈ fib := (Downdraft.mem_fiber_iff _ q).mpr ⟨hp_sdiff, rfl⟩
  have hp_map1 : p ∈ idxList1.map I₁.toPointArray := by
    refine List.mem_map.mpr ⟨I₁.symm ⟨p, hpP⟩, ?_, by simp [InputArray.toPointArray_eq_val]⟩
    simp only [idxList1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    simpa [InputArray.toPointArray_eq_val] using hp_fib
  let pos := (idxList1.map I₁.toPointArray).idxOf p
  have hpos_lt : pos < (idxList1.map I₁.toPointArray).length := List.idxOf_lt_length_iff.mpr hp_map1
  have hpos_idx : pos < idxList1.length := by rwa [List.length_map] at hpos_lt
  have hget1 : I₁.toPointArray (idxList1[pos]'hpos_idx) = p := by
    have h1 := List.getElem_idxOf hpos_lt
    rwa [List.getElem_map] at h1
  have hget2 : I₂.toPointArray (idxList1[pos]'hpos_idx) = p := by
    have h1 := List.getElem_idxOf hpos_lt
    have h2 : (idxList1.map I₁.toPointArray)[pos]? = (idxList1.map I₂.toPointArray)[pos]? :=
      congrArg (fun l ↦ l[pos]?) hmap_eq
    rw [List.getElem?_eq_getElem hpos_lt, List.getElem?_map, List.getElem?_eq_getElem hpos_idx,
      Option.map_some, h1] at h2
    exact (Option.some.inj h2).symm
  have hs1 : I₁.symm ⟨p, hpP⟩ = idxList1[pos]'hpos_idx := by
    apply I₁.injective; apply Subtype.ext; simpa [InputArray.toPointArray_eq_val] using hget1.symm
  have hs2 : I₂.symm ⟨p, hpP⟩ = idxList1[pos]'hpos_idx := by
    apply I₂.injective; apply Subtype.ext; simpa [InputArray.toPointArray_eq_val] using hget2.symm
  exact hp_diff hpP (hs1.trans hs2.symm)

/-! ### Corollary `cor:vmax_bound` (`main.tex:775-780`) -/

/-- General form of Corollary `cor:vmax_bound`: for any strict partial order `lt` with witness
ascension, `vMax P ≤ |OD(P, hullVertices P, lt)| * 3 ^ |P| * |P| ^ |hullVertices P|`. -/
theorem vMax_le_card_orderedDowndraft_mul_of_asc {P : Finset Point2D}
    {lt : Point2D → Point2D → Prop}
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (hasc : ∀ p ∈ P \ hullVertices P, ∀ a b c, IsTriangleWitness P p a b c →
      lt p a ∨ lt p b ∨ lt p c) :
    vMax P ≤
      Fintype.card (OrderedDowndraft P (hullVertices P) lt) *
      3 ^ P.card * P.card ^ (hullVertices P).card := by
  classical
  obtain ⟨W, hW⟩ := exists_validInputs_eq_vMax P
  rw [← hW]
  obtain ⟨Φ, hΦ⟩ := exists_injective_validInputs hirr htrans hasc W
  have h1 : (validInputs P W).card ≤
      Fintype.card (OrderedDowndraft P (hullVertices P) lt ×
        CornerAssignment W × {H : List (Fin P.card) // H ∈ hullLists P}) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective Φ hΦ
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe] at h1
  have h2 := card_cornerAssignment_le W
  have h3 := card_hullLists_le P
  calc (validInputs P W).card
      ≤ Fintype.card (OrderedDowndraft P (hullVertices P) lt) *
          (Fintype.card (CornerAssignment W) * (hullLists P).card) := h1
    _ ≤ Fintype.card (OrderedDowndraft P (hullVertices P) lt) *
          (3 ^ P.card * P.card ^ (hullVertices P).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
    _ = Fintype.card (OrderedDowndraft P (hullVertices P) lt) *
          3 ^ P.card * P.card ^ (hullVertices P).card := (Nat.mul_assoc ..).symm

/-- **Corollary (`cor:vmax_bound`, `main.tex:775-780`)**: specialized to the canonical upper/lower
quadrangle-tree partial order `doubleQuadLt Qpos Qneg` on any nonempty general-position planar
point set `P`. -/
theorem vMax_le_card_orderedDowndraft_mul {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) {Qpos Qneg : QuadTree}
    (hQpos : IsValidQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP) Qpos)
    (hQneg : IsValidQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP)) Qneg) :
    vMax P ≤
      Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg)) *
      3 ^ P.card * P.card ^ (hullVertices P).card :=
  vMax_le_card_orderedDowndraft_mul_of_asc
    (doubleQuadLt_irrefl Qpos Qneg)
    (fun _ _ _ ↦ doubleQuadLt_trans hP hQpos hQneg)
    (fun _ hp _ _ _ hw ↦
      exists_witness_corner_doubleQuadLt hP hgen hQpos hQneg
        (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2 hw)

/-! ### Main Theorem: Universal Optimality of Kirkpatrick–McQueen–Seidel (`main.tex:320-322`) -/

private lemma mul_logb_le_add_logb_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 n ≤ 2 * (n : ℝ) + Real.logb 2 (Nat.factorial n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hexp : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n
  have he4 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at hhalf
    have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      have h1 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hhalf hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_le : Real.exp (n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    have h2 : (Real.exp 1) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he4 n
    have h3 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
      rw [pow_mul]; norm_num
    linarith
  have hpow_le : (n : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) * (Nat.factorial n : ℝ) := by
    have hdiv : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := hexp.trans hexp_le
    rwa [div_le_iff₀ hfac_pos] at hdiv
  have hlhs_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlhs_pos hpow_le
  rw [Real.logb_pow, Real.logb_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hfac_pos.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  linarith

/-- **Main Theorem (`\main`, `main.tex:320-322`, `main.tex:786-810`)**:
Kirkpatrick–McQueen–Seidel (`kmsAlgorithm`) is a correct, universally optimal comparison-based
algorithm for computing the planar convex hull: there is an absolute constant `c > 0`
(explicitly `c = 44000`) such that for every nonempty general-position planar point set `P` and
every correct comparison-based algorithm `A`,
`universalRuntime kmsAlgorithm P ≤ c * universalRuntime A P`. -/
theorem kms_universally_optimal :
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Finset Point2D), 1 ≤ P.card → InGeneralPosition P →
        ∀ (A : ComparisonAlgorithm), IsCorrectAlgorithm A →
          (universalRuntime kmsAlgorithm P : ℝ) ≤ c * (universalRuntime A P : ℝ) := by
  refine ⟨44000, by norm_num, fun P hcard hgen A hA ↦ ?_⟩
  have hP : P.Nonempty := Finset.card_pos.mp (by omega)
  let Qpos := canonicalUpperQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP)
  let Qneg := canonicalUpperQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP))
  have hbal := kms_quadrangleTree_independent_of_order hP hgen
  -- 1. Universal upper bound on kmsAlgorithm:
  have hkms_le : (universalRuntime kmsAlgorithm P : ℝ) ≤
      2200 * ((P.card : ℝ) + (P.card : ℝ) * Real.logb 2 P.card -
        Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg))))
          := by
    have hsup : universalRuntime kmsAlgorithm P ≤
        Nat.floor (2200 * ((P.card : ℝ) + (P.card : ℝ) * Real.logb 2 P.card -
          Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P)
            (doubleQuadLt Qpos Qneg))))) := by
      rw [universalRuntime_le_iff]
      intro I
      exact Nat.le_floor (kms_universal_upper_bound hP hgen I)
    have hnn : 0 ≤ 2200 * ((P.card : ℝ) + (P.card : ℝ) * Real.logb 2 P.card -
        Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P)
          (doubleQuadLt Qpos Qneg)))) := by
      let I0 : InputArray P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
      have h0 : 0 ≤ (kmsAlgorithm.runtime P.card I0.toPointArray : ℝ) := Nat.cast_nonneg _
      exact h0.trans (kms_universal_upper_bound hP hgen I0)
    calc (universalRuntime kmsAlgorithm P : ℝ)
        ≤ (Nat.floor (2200 * ((P.card : ℝ) + (P.card : ℝ) * Real.logb 2 P.card -
            Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P)
              (doubleQuadLt Qpos Qneg))))) : ℝ) := by exact_mod_cast hsup
      _ ≤ _ := Nat.floor_le hnn
  -- 2. Universal lower bound on A (Theorem 1 / theo:algo_lower_bound):
  have hlb := universal_lower_bound hgen hA
  -- 3. Combinatorial bound on vMax P (Corollary cor:vmax_bound):
  have hvmax := vMax_le_card_orderedDowndraft_mul hP hgen hbal.1.toValid hbal.2.toValid
  have hvmax_pos : (0 : ℝ) < (vMax P : ℝ) := by exact_mod_cast vMax_pos hgen
  have hod_pos : (0 : ℝ) < (Fintype.card (OrderedDowndraft P (hullVertices P)
      (doubleQuadLt Qpos Qneg)) : ℝ) := by
    rw [card_orderedDowndraft_doubleQuadLt hP hgen hbal.1.toValid hbal.2.toValid, Nat.cast_mul]
    exact mul_pos (by exact_mod_cast card_orderedDowndraft_pos_of_valid hbal.1.toValid)
      (by exact_mod_cast card_orderedDowndraft_pos_of_valid hbal.2.toValid)
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hfac_pos : (0 : ℝ) < (Nat.factorial P.card : ℝ) := by exact_mod_cast Nat.factorial_pos P.card
  have hlog_vmax : Real.logb 2 (vMax P) ≤
      Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg))) +
      2 * (P.card : ℝ) + ((hullVertices P).card : ℝ) * Real.logb 2 P.card := by
    have hvmax_r : (vMax P : ℝ) ≤
        (Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg)) : ℝ) *
        (3 : ℝ) ^ P.card * (P.card : ℝ) ^ (hullVertices P).card := by exact_mod_cast hvmax
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hvmax_pos hvmax_r
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ P.card := pow_pos (by norm_num) _
    have hnk_pos : (0 : ℝ) < (P.card : ℝ) ^ (hullVertices P).card := pow_pos hP_pos _
    rw [Real.logb_mul (mul_pos hod_pos h3_pos).ne' hnk_pos.ne',
      Real.logb_mul hod_pos.ne' h3_pos.ne', Real.logb_pow, Real.logb_pow] at hlog
    have hlog3 : Real.logb 2 3 ≤ 2 := by
      have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h34
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have h3mul : (P.card : ℝ) * Real.logb 2 3 ≤ (P.card : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
    linarith
  have hstirl := mul_logb_le_add_logb_factorial hcard
  have hdiv_log : Real.logb 2 ((Nat.factorial P.card : ℝ) / (vMax P : ℝ)) =
      Real.logb 2 (Nat.factorial P.card) - Real.logb 2 (vMax P) :=
    Real.logb_div hfac_pos.ne' hvmax_pos.ne'
  have hdiv_nn : 0 ≤ Real.logb 2 ((Nat.factorial P.card : ℝ) / (vMax P : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    rw [one_le_div hvmax_pos]
    exact_mod_cast vMax_le_factorial P
  have hk_nn : 0 ≤ ((hullVertices P).card : ℝ) * Real.logb 2 P.card := by
    refine mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) ?_)
    exact_mod_cast hcard
  have hcore : (P.card : ℝ) + (P.card : ℝ) * Real.logb 2 P.card -
      Real.logb 2 (Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg))) ≤
      5 * ((P.card : ℝ) + Real.logb 2 ((Nat.factorial P.card : ℝ) / (vMax P : ℝ)) +
        ((hullVertices P).card : ℝ) * Real.logb 2 P.card) := by
    linarith
  linarith

end Papers.arxiv_2505_01194
