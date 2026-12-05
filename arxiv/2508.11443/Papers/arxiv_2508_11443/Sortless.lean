module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Henrich Due, Martin Elsman, Troels
   Henriksen, "Towards Efficient Hash Maps in Functional Array Languages", arXiv:2508.11443,
   https://arxiv.org/abs/2508.11443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11443.Flattened
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Sortless Data-Parallel Two-Level Construction (`arXiv:2508.11443`, Section 2.5)

Formalizes the sortless data-parallel two-level hash set construction (`main.tex:595-654`) of
Due, Elsman, and Henriksen (*Towards Efficient Hash Maps in Functional Array Languages*,
`arXiv:2508.11443`), proves its literal round-by-round equivalence with the flattened construction
of Section 2.4 (and hence its well-formedness, collision-freedom, and agreement with the
functional construction of Section 2.3), and provides a concrete multi-round witness.

## Main definitions

* `Papers.arxiv_2508_11443.segHashesSortless`: sortless `seghashes` (`main.tex:621-627`).
* `Papers.arxiv_2508_11443.segMake2AuxSortless`: sortless `segmake'_2` (`main.tex:632-644`).
* `Papers.arxiv_2508_11443.segMake2Sortless`: sortless `segmake_2` (`main.tex:608-617`).
* `Papers.arxiv_2508_11443.make1Sortless`: sortless `make_1` (`main.tex:598-604`).

## Main results

* `Papers.arxiv_2508_11443.segMake2AuxSortless_eq_segMake2AuxFlat`: exact round-by-round
  equality of sortless and flattened `segmake'_2` under the tag-key multiset invariant
  `okeys.Perm ((repiota (ishape.map Prod.snd)).zip flatKeys)`.
* `Papers.arxiv_2508_11443.make1Sortless_eq_make1Flat`: `make1Sortless` produces the literally
  identical `Option (HashConstruction Seed)` as `make1Flat`.
* `Papers.arxiv_2508_11443.make1Sortless_isCollisionFree`: every construction returned by
  `make1Sortless` on a non-empty key list is well-formed and collision-free.
* `Papers.arxiv_2508_11443.derivation_nonvacuity_witness`: concrete 4-key witness exercising a
  Level-1 collision and a Level-2 retry round across both `make1Flat` and `make1Sortless`.
-/

public section

namespace Papers.arxiv_2508_11443

/-! ### Section 2.5: Sortless Construction (`main.tex:595-654`) -/

/-- Sortless `seghashes` (`main.tex:621-627`, repairing the `okeys` parameter typo at
`main.tex:626`): hashes each tagged pair `(o, key)` using active bucket `o`. -/
def segHashesSortless {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (shape : List ℕ) (consts : List Seed) (okeys : List (ℕ × α)) : List ℕ :=
  okeys.map (segHashEntry hash defaultSeed shape consts)

/-- Sortless recursive worker `segmake'_2` (`main.tex:632-644`): avoids sorting keys by carrying
each key's active subarray index `o` and re-indexing via `presum collisions` after each round. -/
def segMake2AuxSortless {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) :
    ℕ → ℕ → List (ℕ × α) → List (ℕ × ℕ) → Option (List (ℕ × Seed))
  | _, _, [], _ => some []
  | _, 0, _ :: _, _ => none
  | t, fuel + 1, okeys@(_ :: _), ishape =>
    let shape := ishape.map Prod.snd
    let consts := ishape.map fun p ↦ seeds p.1 t
    let hashes := segHashesSortless hash defaultSeed shape consts okeys
    let collisions := segCollisions shape hashes
    let (ishape', iconsts') := segResult ishape consts collisions
    let keys' := okeys.filter fun p ↦ collisions.getD p.1 false
    let offsets := presum (collisions.map fun b ↦ if b then 1 else 0)
    let keys'' := keys'.map fun p ↦ (offsets.getD p.1 0, p.2)
    (segMake2AuxSortless hash defaultSeed seeds (t + 1) fuel keys'' ishape').map (iconsts' ++ ·)

/-- Sortless `segmake_2` (`main.tex:608-617`). -/
def segMake2Sortless {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (shape : List ℕ) (keys : List α) (hashes : List ℕ) :
    Option (List Seed) :=
  let n := shape.length
  let offsets := presum (shape.map fun s ↦ if s != 0 then 1 else 0)
  let koffsets := hashes.map fun i ↦ offsets.getD i 0
  let okeys := koffsets.zip keys
  let ishape := ((List.range n).zip shape).filter fun p ↦ p.2 != 0
  (segMake2AuxSortless hash defaultSeed seeds 0 fuel okeys ishape).map fun res ↦
    let (is, consts) := res.unzip
    scatter (List.replicate n defaultSeed) is consts

/-- Sortless Level-1 construction `make_1` (`main.tex:598-604`). -/
def make1Sortless {Seed α : Type*} (hash : Seed → α → ℕ) (const defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (keys : List α) : Option (HashConstruction Seed) :=
  let n := keys.length
  let hashes := keys.map (levelOneHash hash n const)
  let shape := hist n hashes (List.replicate n 1)
  (segMake2Sortless hash defaultSeed seeds fuel shape keys hashes).map fun consts ↦ ⟨const, consts⟩

/-! ### Exact Equivalence: Sortless = Flattened -/

private theorem repiota_filter_reindex (shape : List ℕ) (collisions : List Bool)
    (hlen : collisions.length = shape.length) :
    let offsets := presum (collisions.map fun b ↦ if b then 1 else 0)
    ((repiota shape).filter fun o ↦ collisions.getD o false).map (fun o ↦ offsets.getD o 0) =
      repiota (((shape.zip collisions).filter Prod.snd).map Prod.fst) := by
  intro offsets
  have haux : ∀ (k r : ℕ) (sh : List ℕ) (cs : List Bool),
      cs.length = sh.length →
      let pref := fun j : ℕ ↦ r + ((cs.take (j - k)).map fun b ↦ if b then 1 else 0).sum
      (((((List.range' k sh.length).zip sh).flatMap fun p ↦ List.replicate p.2 p.1).filter
          fun o ↦ cs.getD (o - k) false).map pref) =
        ((List.range' r (((sh.zip cs).filter Prod.snd).map Prod.fst).length).zip
          (((sh.zip cs).filter Prod.snd).map Prod.fst)).flatMap
          fun p ↦ List.replicate p.2 p.1 := by
    intro k r sh
    induction sh generalizing k r with
    | nil =>
      intro cs hcs
      cases cs <;> simp_all
    | cons s ss ih =>
      intro cs hcs
      cases cs with
      | nil => simp at hcs
      | cons c cs =>
        simp only [List.length_cons, Nat.succ.injEq] at hcs
        have hflat : (((List.range' k (ss.length + 1)).zip (s :: ss)).flatMap
            fun p ↦ List.replicate p.2 p.1) =
            List.replicate s k ++
              (((List.range' (k + 1) ss.length).zip ss).flatMap
                fun p ↦ List.replicate p.2 p.1) := by
          simp [List.range'_succ]
        simp only [List.length_cons, hflat, List.filter_append, List.map_append,
          List.zip_cons_cons, List.filter_cons]
        have htail_fil : ((((List.range' (k + 1) ss.length).zip ss).flatMap
            fun p ↦ List.replicate p.2 p.1).filter fun o ↦ (c :: cs).getD (o - k) false) =
            ((((List.range' (k + 1) ss.length).zip ss).flatMap
              fun p ↦ List.replicate p.2 p.1).filter fun o ↦ cs.getD (o - (k + 1)) false) := by
          apply List.filter_congr
          intro o ho
          rw [List.mem_flatMap] at ho
          obtain ⟨p, hp, hpo⟩ := ho
          have hp1 := (List.of_mem_zip hp).1
          rw [List.mem_range'] at hp1
          have ho_eq : o = p.1 := (List.mem_replicate.mp hpo).2
          have hsub : o - k = (o - (k + 1)) + 1 := by omega
          simp [hsub]
        cases c with
        | true =>
          have hhead_fil : (List.replicate s k).filter (fun o ↦ (true :: cs).getD (o - k) false) =
              List.replicate s k := by
            rw [List.filter_eq_self]
            intro o ho
            simp [(List.mem_replicate.mp ho).2]
          have hhead_map : (List.replicate s k).map
              (fun j ↦ r + (((true :: cs).take (j - k)).map fun b ↦ if b then 1 else 0).sum) =
              List.replicate s r := by
            simp
          have htail_map : (((((List.range' (k + 1) ss.length).zip ss).flatMap
              fun p ↦ List.replicate p.2 p.1).filter fun o ↦ cs.getD (o - (k + 1)) false).map
              fun j ↦ r + (((true :: cs).take (j - k)).map fun b ↦ if b then 1 else 0).sum) =
              (((((List.range' (k + 1) ss.length).zip ss).flatMap
                fun p ↦ List.replicate p.2 p.1).filter fun o ↦ cs.getD (o - (k + 1)) false).map
                fun j ↦ (r + 1) +
                  ((cs.take (j - (k + 1))).map fun b ↦ if b then 1 else 0).sum) := by
            apply List.map_congr_left
            intro o ho
            have ho' := (List.mem_filter.mp ho).1
            rw [List.mem_flatMap] at ho'
            obtain ⟨p, hp, hpo⟩ := ho'
            have hp1 := (List.of_mem_zip hp).1
            rw [List.mem_range'] at hp1
            have ho_eq : o = p.1 := (List.mem_replicate.mp hpo).2
            have hsub : o - k = (o - (k + 1)) + 1 := by omega
            simp only [hsub, List.take_succ_cons, List.map_cons, ↓reduceIte, List.sum_cons]
            omega
          rw [hhead_fil, hhead_map, htail_fil, htail_map, ih (k + 1) (r + 1) cs hcs]
          simp [List.range'_succ]
        | false =>
          have hhead_fil : (List.replicate s k).filter (fun o ↦ (false :: cs).getD (o - k) false) =
              [] := by
            rw [List.filter_eq_nil_iff]
            intro o ho
            simp [(List.mem_replicate.mp ho).2]
          have htail_map : (((((List.range' (k + 1) ss.length).zip ss).flatMap
              fun p ↦ List.replicate p.2 p.1).filter fun o ↦ cs.getD (o - (k + 1)) false).map
              fun j ↦ r + (((false :: cs).take (j - k)).map fun b ↦ if b then 1 else 0).sum) =
              (((((List.range' (k + 1) ss.length).zip ss).flatMap
                fun p ↦ List.replicate p.2 p.1).filter fun o ↦ cs.getD (o - (k + 1)) false).map
                fun j ↦ r + ((cs.take (j - (k + 1))).map fun b ↦ if b then 1 else 0).sum) := by
            apply List.map_congr_left
            intro o ho
            have ho' := (List.mem_filter.mp ho).1
            rw [List.mem_flatMap] at ho'
            obtain ⟨p, hp, hpo⟩ := ho'
            have hp1 := (List.of_mem_zip hp).1
            rw [List.mem_range'] at hp1
            have ho_eq : o = p.1 := (List.mem_replicate.mp hpo).2
            have hsub : o - k = (o - (k + 1)) + 1 := by omega
            simp [hsub]
          rw [hhead_fil, List.map_nil, List.nil_append, htail_fil, htail_map, ih (k + 1) r cs hcs]
          simp
  have hmap_eq : ((repiota shape).filter fun o ↦ collisions.getD o false).map
      (fun o ↦ offsets.getD o 0) =
      ((repiota shape).filter fun o ↦ collisions.getD o false).map
        (fun o ↦ 0 + ((collisions.take (o - 0)).map fun b ↦ if b then 1 else 0).sum) := by
    apply List.map_congr_left
    intro o ho
    have ho_mem := (List.mem_filter.mp ho).1
    rw [repiota_eq_flatMap, List.mem_flatMap] at ho_mem
    obtain ⟨p, hp, hpo⟩ := ho_mem
    have hp1 : p.1 < shape.length := List.mem_range.mp (List.of_mem_zip hp).1
    have ho_eq : o = p.1 := (List.mem_replicate.mp hpo).2
    have ho_lt : o < collisions.length := by omega
    have ho_off : o < offsets.length := by simp [offsets, ho_lt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho_off, Option.getD_some]
    simp only [offsets, Nat.zero_add, Nat.sub_zero]
    rw [presum_getElem_eq_take_sum _ o (by simp [ho_lt]), ← List.map_take]
  rw [hmap_eq, repiota_eq_flatMap, repiota_eq_flatMap]
  simpa [List.range_eq_range'] using haux 0 0 shape collisions hlen

private theorem zip_map_fst_snd {α β : Type*} (l : List (α × β)) :
    (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [ih]

private theorem zip_filter_fst_map_fst {α : Type*} (p : ℕ → Bool) (l₁ : List ℕ) (l₂ : List α)
    (hlen : l₁.length = l₂.length) :
    ((l₁.zip l₂).filter fun q ↦ p q.1).map Prod.fst = l₁.filter p := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp_all
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.filter_cons]
      cases p a <;> simp [ih bs hlen]

private theorem zip_filter_fst_map_snd {α : Type*} (p : ℕ → Bool) (l₁ : List ℕ) (l₂ : List α)
    (hlen : l₁.length = l₂.length) :
    ((l₁.zip l₂).filter fun q ↦ p q.1).map Prod.snd =
      (((l₁.map p).zip l₂).filter Prod.fst).map Prod.snd := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp_all
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
      cases p a <;> simp [ih bs hlen]

/-- **Round-by-round exact equivalence of Sortless and Flattened `segmake'_2`
(`main.tex:567-577` vs. `main.tex:632-644`)**: whenever `okeys` is a permutation of
`(repiota (ishape.map Prod.snd)).zip flatKeys`, `segMake2AuxSortless` returns the **literally
identical** `Option (List (ℕ × Seed))` as `segMake2AuxFlat`. -/
theorem segMake2AuxSortless_eq_segMake2AuxFlat {Seed α : Type*} (hash : Seed → α → ℕ)
    (defaultSeed : Seed) (seeds : ℕ → ℕ → Seed) (t fuel : ℕ) (ishape : List (ℕ × ℕ))
    (okeys : List (ℕ × α)) (flatKeys : List α)
    (hlen : flatKeys.length = (ishape.map Prod.snd).sum)
    (hperm : okeys.Perm ((repiota (ishape.map Prod.snd)).zip flatKeys)) :
    segMake2AuxSortless hash defaultSeed seeds t fuel okeys ishape =
      segMake2AuxFlat hash defaultSeed seeds t fuel ishape flatKeys := by
  induction fuel generalizing t ishape okeys flatKeys with
  | zero =>
    cases okeys with
    | nil =>
      have hzip_nil : ((repiota (ishape.map Prod.snd)).zip flatKeys) = [] :=
        (List.Perm.nil_eq hperm).symm
      have hfl_nil : flatKeys = [] := by
        have hlen_z := congrArg List.length hzip_nil
        simp only [List.length_zip, repiota_length, ← hlen, min_self, List.length_nil] at hlen_z
        exact List.eq_nil_of_length_eq_zero hlen_z
      simp [hfl_nil, segMake2AuxSortless]
    | cons _ _ =>
      have hfl_ne : flatKeys ≠ [] := by
        intro hnil
        rw [hnil, List.zip_nil_right] at hperm
        cases List.Perm.nil_eq hperm.symm
      cases flatKeys with
      | nil => exact absurd rfl hfl_ne
      | cons _ _ => simp [segMake2AuxSortless]
  | succ fuel ih =>
    cases okeys with
    | nil =>
      have hzip_nil : ((repiota (ishape.map Prod.snd)).zip flatKeys) = [] :=
        (List.Perm.nil_eq hperm).symm
      have hfl_nil : flatKeys = [] := by
        have hlen_z := congrArg List.length hzip_nil
        simp only [List.length_zip, repiota_length, ← hlen, min_self, List.length_nil] at hlen_z
        exact List.eq_nil_of_length_eq_zero hlen_z
      simp [hfl_nil, segMake2AuxSortless]
    | cons ok oks =>
      have hfl_ne : flatKeys ≠ [] := by
        intro hnil
        rw [hnil, List.zip_nil_right] at hperm
        cases List.Perm.nil_eq hperm.symm
      cases flatKeys with
      | nil => exact absurd rfl hfl_ne
      | cons fk fks =>
        set okeys := ok :: oks
        set flatKeys := fk :: fks
        set shape := ishape.map Prod.snd
        set consts := ishape.map fun p ↦ seeds p.1 t
        have hhash_perm : (segHashesSortless hash defaultSeed shape consts okeys).Perm
            (segHashesFlat hash defaultSeed shape consts flatKeys) := by
          rw [segHashesFlat_eq_map]
          exact hperm.map (segHashEntry hash defaultSeed shape consts)
        have hcol_eq : segCollisions shape (segHashesSortless hash defaultSeed shape consts okeys) =
            segCollisions shape (segHashesFlat hash defaultSeed shape consts flatKeys) :=
          segCollisions_eq_of_perm shape hhash_perm
        set collisions := segCollisions shape (segHashesFlat hash defaultSeed shape consts flatKeys)
        set resPair := segResult ishape consts collisions
        set ishape' := resPair.1
        set iconsts' := resPair.2
        set offsets := presum (collisions.map fun b ↦ if b then 1 else 0)
        set keys' := okeys.filter fun p ↦ collisions.getD p.1 false
        set keys'' := keys'.map fun p ↦ (offsets.getD p.1 0, p.2)
        set flatKeys' := segKeys shape collisions flatKeys
        have hcol_len : collisions.length = shape.length := by simp [collisions]
        have hshape'_eq : ishape'.map Prod.snd =
            ((shape.zip collisions).filter Prod.snd).map Prod.fst :=
          segResult_fst_map_snd ishape consts collisions (by simpa [shape] using hcol_len)
        have hzip_len : (repiota shape).length = flatKeys.length := by
          rw [repiota_length, ← hlen]
        have hfil_fst : ((((repiota shape).zip flatKeys).filter
            fun p ↦ collisions.getD p.1 false).map fun p ↦ (offsets.getD p.1 0, p.2)).map
            Prod.fst = repiota (ishape'.map Prod.snd) := by
          rw [hshape'_eq, ← repiota_filter_reindex shape collisions hcol_len]
          have h1 : ((((repiota shape).zip flatKeys).filter
              fun p ↦ collisions.getD p.1 false).map fun p ↦ (offsets.getD p.1 0, p.2)).map
              Prod.fst =
              ((((repiota shape).zip flatKeys).filter
                fun p ↦ collisions.getD p.1 false).map Prod.fst).map
                fun o ↦ offsets.getD o 0 := by
            simp only [List.map_map]
            rfl
          rw [h1, zip_filter_fst_map_fst (fun o ↦ collisions.getD o false) _ _ hzip_len]
        have hfil_snd : ((((repiota shape).zip flatKeys).filter
            fun p ↦ collisions.getD p.1 false).map fun p ↦ (offsets.getD p.1 0, p.2)).map
            Prod.snd = flatKeys' := by
          have h1 : ((((repiota shape).zip flatKeys).filter
              fun p ↦ collisions.getD p.1 false).map fun p ↦ (offsets.getD p.1 0, p.2)).map
              Prod.snd =
              (((repiota shape).zip flatKeys).filter
                fun p ↦ collisions.getD p.1 false).map Prod.snd := by
            simp only [List.map_map]
            rfl
          rw [h1]
          dsimp only [flatKeys']
          rw [segKeys_eq_filter_zip]
          exact zip_filter_fst_map_snd (fun o ↦ collisions.getD o false) _ _ hzip_len
        have hflat_zip_eq : ((((repiota shape).zip flatKeys).filter
              fun p ↦ collisions.getD p.1 false).map fun p ↦ (offsets.getD p.1 0, p.2)) =
            (repiota (ishape'.map Prod.snd)).zip flatKeys' := by
          rw [← hfil_fst, ← hfil_snd, zip_map_fst_snd]
        have hperm' : keys''.Perm ((repiota (ishape'.map Prod.snd)).zip flatKeys') := by
          rw [← hflat_zip_eq]
          exact (hperm.filter _).map _
        have hlen' : flatKeys'.length = (ishape'.map Prod.snd).sum := by
          have hf1 := congrArg List.length hfil_fst
          have hf2 := congrArg List.length hfil_snd
          simp only [List.length_map, repiota_length] at hf1 hf2
          omega
        have hsort_step : segMake2AuxSortless hash defaultSeed seeds t (fuel + 1) okeys ishape =
            (segMake2AuxSortless hash defaultSeed seeds (t + 1) fuel keys'' ishape').map
              (iconsts' ++ ·) := by
          change (segMake2AuxSortless hash defaultSeed seeds (t + 1) fuel
              ((okeys.filter fun p ↦ (segCollisions shape
                (segHashesSortless hash defaultSeed shape consts okeys)).getD p.1 false).map
                fun p ↦ ((presum ((segCollisions shape
                  (segHashesSortless hash defaultSeed shape consts okeys)).map
                  fun b ↦ if b then 1 else 0)).getD p.1 0, p.2))
              (segResult ishape consts (segCollisions shape
                (segHashesSortless hash defaultSeed shape consts okeys))).1).map
              ((segResult ishape consts (segCollisions shape
                (segHashesSortless hash defaultSeed shape consts okeys))).2 ++ ·) = _
          simp only [hcol_eq, collisions, resPair, ishape', iconsts', offsets, keys', keys'']
        rw [hsort_step, segMake2AuxFlat_succ_cons]
        exact congrArg (Option.map (iconsts' ++ ·))
          (ih (t + 1) ishape' keys'' flatKeys' hlen' hperm')

/-- **Exact equivalence of Sortless and Flattened constructions (`main.tex:595-654`)**: under the
same Level-1 seed `const` and per-round Level-2 seeds, `make1Sortless` produces the **literally
identical** `Option (HashConstruction Seed)` as `make1Flat`. -/
theorem make1Sortless_eq_make1Flat {Seed α : Type*} (hash : Seed → α → ℕ)
    (const defaultSeed : Seed) (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (keys : List α) :
    make1Sortless hash const defaultSeed seeds fuel keys =
      make1Flat hash const defaultSeed seeds fuel keys := by
  by_cases hne : keys = []
  · subst hne
    rw [make1Flat_eq_map]
    simp [make1Sortless, segMake2Sortless, segMake2AuxSortless, dpSort_eq_map_mergeSort]
  · have hpos : 0 < keys.length := List.length_pos_iff.mpr hne
    set n := keys.length
    set hashes := keys.map (levelOneHash hash n const)
    set shape := hist n hashes (List.replicate n 1)
    set offsets := presum (shape.map fun s ↦ if s != 0 then 1 else 0)
    set koffsets := hashes.map fun i ↦ offsets.getD i 0
    set okeys := koffsets.zip keys
    set skeys := dpSort (hashes.zip keys)
    set ishape := ((List.range n).zip shape).filter fun p ↦ p.2 != 0
    have hhs_bound : ∀ h ∈ hashes, h < n := by
      intro h hh
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hh
      exact levelOneHash_lt hash hpos const k
    have hshape_len : shape.length = n := by simp [shape]
    have hishape_snd : ishape.map Prod.snd = shape.filter (· != 0) := by
      have haux : ∀ (k : ℕ) (sh : List ℕ),
          (((List.range' k sh.length).zip sh).filter fun p ↦ p.2 != 0).map Prod.snd =
            sh.filter (· != 0) := by
        intro k sh
        induction sh generalizing k with
        | nil => simp
        | cons s ss ih =>
          simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
          cases s <;> simp [ih (k + 1)]
      simpa [ishape, ← hshape_len, List.range_eq_range'] using haux 0 shape
    have hsum_ishape : (ishape.map Prod.snd).sum = n := by
      rw [hishape_snd]
      have hfil_sum : (shape.filter (· != 0)).sum = shape.sum := by
        clear hishape_snd
        induction shape with
        | nil => simp
        | cons s ss ih => cases s <;> simp [ih]
      rw [hfil_sum]
      have hlen_hs : hashes.length = n := by simp [hashes, n]
      simpa only [shape, ← hlen_hs] using sum_hist_rep_one n hashes hhs_bound
    have hskeys_len : skeys.length = (ishape.map Prod.snd).sum := by
      rw [hsum_ishape]
      simp [skeys, hashes, n]
    have hperm0 : okeys.Perm ((repiota (ishape.map Prod.snd)).zip skeys) := by
      let le : (ℕ × α) → (ℕ × α) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
      have hok_eq : okeys = (hashes.zip keys).map fun p ↦ (offsets.getD p.1 0, p.2) := by
        apply List.ext_getElem (by simp [okeys, koffsets, hashes, n])
        intro i hi₁ hi₂
        simp [okeys, koffsets]
      have hsorted_perm : ((hashes.zip keys).mergeSort le).Perm (hashes.zip keys) :=
        List.mergeSort_perm (hashes.zip keys) le
      have hrepiota_eq : repiota (ishape.map Prod.snd) =
          (((hashes.zip keys).mergeSort le).map Prod.fst).map fun j ↦ offsets.getD j 0 := by
        have htrans : ∀ a b c : ℕ × α, le a b = true → le b c = true → le a c = true := by
          intro a b c hab hbc
          simp only [le, decide_eq_true_eq] at hab hbc ⊢
          exact Nat.le_trans hab hbc
        have htotal : ∀ a b : ℕ × α, (le a b || le b a) = true := by
          intro a b
          simp only [le, Bool.or_eq_true, decide_eq_true_eq]
          exact Nat.le_total a.1 b.1
        have hsorted : ((hashes.zip keys).mergeSort le).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
          simpa [le] using List.pairwise_mergeSort htrans htotal (hashes.zip keys)
        have hbound' : ∀ p ∈ (hashes.zip keys).mergeSort le, p.1 < n := fun p hp ↦
          hhs_bound p.1 (List.of_mem_zip (hsorted_perm.subset hp)).1
        have hfst_eq : ((hashes.zip keys).mergeSort le).map Prod.fst = repiota shape := by
          have h1 : (hashes.zip keys).mergeSort le =
              ((List.range n).map fun j ↦ (hashes.zip keys).filter fun p ↦ p.1 == j).flatten := by
            rw [sorted_eq_flatten_filter n _ hsorted hbound']
            congr 1
            apply List.map_congr_left
            intro j _
            exact filter_mergeSort_fst j (hashes.zip keys)
          rw [h1, List.map_flatten, List.map_map]
          have hbuck : ∀ j ∈ List.range n,
              ((hashes.zip keys).filter fun p ↦ p.1 == j).map Prod.fst =
                List.replicate (shape.getD j 0) j := by
            intro j hj
            rw [List.mem_range] at hj
            have hlen_hk : hashes.length = keys.length := by simp [hashes]
            have hget_sh : shape.getD j 0 = hashes.count j := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simpa [shape] using hj), Option.getD_some]
              have h1 := hist_rep_one_getElem n hashes hj
              simpa [shape, n, hlen_hk] using h1
            rw [hget_sh]
            have hcnt : ((hashes.zip keys).filter fun p ↦ p.1 == j).length = hashes.count j := by
              have hm := groupby_map_length_eq_hist n hashes keys hlen_hk
              have hget : ((groupby n hashes keys).map List.length)[j]'(by simp [hj]) =
                  (hist n hashes (List.replicate keys.length 1))[j]'(by simp [hj]) := by
                simp only [hm]
              rw [List.getElem_map, groupby_getElem n hashes keys hj, List.length_map] at hget
              rw [hget]
              have h1 := hist_rep_one_getElem n hashes hj
              simpa [hlen_hk] using h1
            apply List.eq_replicate_iff.mpr
            refine ⟨by simpa using hcnt, ?_⟩
            intro x hx
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact beq_iff_eq.mp (List.mem_filter.mp hp).2
          have hrep_map : repiota shape =
              ((List.range n).map fun j ↦ List.replicate (shape.getD j 0) j).flatten := by
            rw [repiota_eq_flatMap, List.flatMap_def, hshape_len]
            congr 1
            apply List.ext_getElem (by simp [hshape_len])
            intro j hj₁ hj₂
            have hjn : j < n := by simpa using hj₂
            simp only [List.getElem_map, List.getElem_zip, List.getElem_range,
              List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_getElem (by simpa [hshape_len] using hjn), Option.getD_some]
          rw [hrep_map]
          congr 1
          exact List.map_congr_left hbuck
        rw [hfst_eq, hishape_snd]
        have hcol_ne : (shape.map fun s ↦ s != 0).length = shape.length := by simp
        have hreidx := repiota_filter_reindex shape (shape.map fun s ↦ s != 0) hcol_ne
        have hfil_all : (repiota shape).filter (fun o ↦ (shape.map fun s ↦ s != 0).getD o false) =
            repiota shape := by
          rw [List.filter_eq_self]
          intro o ho
          rw [repiota_eq_flatMap, List.mem_flatMap] at ho
          obtain ⟨p, hp, hpo⟩ := ho
          have hmem_rep := List.mem_replicate.mp hpo
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
          have hi' : i < shape.length := by simpa using hi
          have hi_eq : i = p.1 := by simpa [List.getElem_zip] using congrArg Prod.fst hget
          have hp1_lt : p.1 < shape.length := hi_eq ▸ hi'
          have hp2 : shape[p.1]'hp1_lt = p.2 := by
            simpa [List.getElem_zip, hi_eq] using congrArg Prod.snd hget
          rw [hmem_rep.2, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hp1_lt, Option.map_some, Option.getD_some, hp2]
          exact bne_iff_ne.mpr hmem_rep.1
        have hfil_sh : ((shape.zip (shape.map fun s ↦ s != 0)).filter Prod.snd).map Prod.fst =
            shape.filter (· != 0) := by
          clear hfil_all hreidx hcol_ne hfst_eq
          induction shape with
          | nil => simp
          | cons s ss ih => cases s <;> simp [ih]
        have hind_eq : ((shape.map fun s ↦ s != 0).map fun b ↦ if b then 1 else 0) =
            (shape.map fun s ↦ if s != 0 then 1 else 0) := by
          rw [List.map_map]
          rfl
        simp only [hfil_all, hfil_sh, hind_eq] at hreidx
        exact hreidx.symm
      have hzip_eq : (repiota (ishape.map Prod.snd)).zip skeys =
          ((hashes.zip keys).mergeSort le).map fun p ↦ (offsets.getD p.1 0, p.2) := by
        rw [hrepiota_eq]
        dsimp only [skeys]
        rw [dpSort_eq_map_mergeSort, List.map_map]
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        simp [le]
      rw [hok_eq, hzip_eq]
      exact hsorted_perm.symm.map _
    rw [make1Flat_eq_map]
    unfold make1Sortless segMake2Sortless
    dsimp only
    rw [hist_length]
    change ((segMake2AuxSortless hash defaultSeed seeds 0 fuel okeys ishape).map fun res ↦
        scatter (List.replicate n defaultSeed) res.unzip.1 res.unzip.2).map
        (fun consts ↦ (⟨const, consts⟩ : HashConstruction Seed)) =
      ((segMake2AuxFlat hash defaultSeed seeds 0 fuel ishape skeys).map fun res ↦
        scatter (List.replicate n defaultSeed) res.unzip.1 res.unzip.2).map
        (fun consts ↦ (⟨const, consts⟩ : HashConstruction Seed))
    rw [segMake2AuxSortless_eq_segMake2AuxFlat hash defaultSeed seeds 0 fuel ishape okeys skeys
      hskeys_len hperm0]

/-- **Correctness of Sortless `make_1` (`main.tex:598-654`)**: every construction returned by
`make1Sortless` on a non-empty key list is well-formed and collision-free. -/
theorem make1Sortless_isCollisionFree {Seed α : Type*} [DecidableEq α] (hash : Seed → α → ℕ)
    (const defaultSeed : Seed) (seeds : ℕ → ℕ → Seed) (fuel : ℕ) {keys : List α}
    (hne : keys ≠ []) {hc : HashConstruction Seed}
    (h : make1Sortless hash const defaultSeed seeds fuel keys = some hc) :
    IsWellFormed hash keys hc ∧ IsCollisionFree hash keys hc := by
  rw [make1Sortless_eq_make1Flat] at h
  have hspec := make1Flat_eq_make1Functional_on_nonempty hash const defaultSeed seeds fuel hne h
  exact ⟨hspec.1, hspec.2.1⟩

/-! ### Non-degenerate concrete joint-hypothesis witness -/

/-- Non-degenerate concrete witness (4 distinct keys with a Level-1 bucket collision and a Level-2
retry round where round 0 collides and round 1 succeeds) showing `make1Flat` and `make1Sortless`
both succeed with identical collision-free constructions. -/
theorem derivation_nonvacuity_witness :
    let hash : ℕ → ℕ → ℕ := fun c k ↦ c * k
    let keys : List ℕ := [0, 4, 8, 1]
    let seeds : ℕ → ℕ → ℕ := fun _ t ↦ if t = 0 then 0 else 1
    ∃ hc : HashConstruction ℕ,
      make1Sortless hash 1 0 seeds 2 keys = some hc ∧
      make1Flat hash 1 0 seeds 2 keys = some hc ∧
      IsWellFormed hash keys hc ∧ IsCollisionFree hash keys hc := by
  intro hash keys seeds
  set hs := keys.map (levelOneHash hash keys.length 1)
  set bksAll := groupby keys.length hs keys
  set bks := ((List.range keys.length).zip bksAll).filter fun p ↦ !p.2.isEmpty
  obtain ⟨hflat_eq, hishape_eq, hnd_bks, hne_bks⟩ :=
    make1Flat_bks_decomp hash 1 (keys := keys) (by simp [keys])
  have hhs_eq : hs = [0, 0, 0, 1] := by
    simp [hs, keys, levelOneHash_eq_mod, hash]
  have hbk0 : bksAll[0]'(by simp [bksAll, keys]) = [0, 4, 8] := by
    rw [groupby_getElem (hj := by simp [keys]), hhs_eq]; decide
  have hbk1 : bksAll[1]'(by simp [bksAll, keys]) = [1] := by
    rw [groupby_getElem (hj := by simp [keys]), hhs_eq]; decide
  have hbk2 : bksAll[2]'(by simp [bksAll, keys]) = [] := by
    rw [groupby_getElem (hj := by simp [keys]), hhs_eq]; decide
  have hbk3 : bksAll[3]'(by simp [bksAll, keys]) = [] := by
    rw [groupby_getElem (hj := by simp [keys]), hhs_eq]; decide
  have hall : ∀ p ∈ bks, (make2FuelFrom hash (seeds p.1) 0 2 p.2).isSome := by
    intro p hp
    have hmem_zip := (List.mem_filter.mp hp).1
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_zip
    have hi4 : i < 4 := by simpa [bksAll, keys] using hi
    have hp_eq : p = (i, bksAll[i]'(by simpa [bksAll, keys] using hi4)) := by
      simpa [List.getElem_zip] using hget.symm
    rw [hp_eq]
    have hne_p : bksAll[i]'(by simpa [bksAll, keys] using hi4) ≠ [] := by
      simpa [hp_eq] using hne_bks p hp
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl
    · rw [hbk0, make2FuelFrom_succ]
      have hnc1 : hasCollision (levelTwoHashes hash (seeds 0 1) [0, 4, 8]) = false := by
        rw [hasCollision_eq_false_iff_nodup]
        · rw [levelTwoHashes_eq_map]; decide
        · intro v hv
          rw [levelTwoHashes_eq_map, List.mem_map] at hv
          obtain ⟨x, _, rfl⟩ := hv
          rw [levelTwoHashes_length]
          exact Nat.mod_lt _ (by decide)
      cases hasCollision (levelTwoHashes hash (seeds 0 0) [0, 4, 8]) with
      | false => simp
      | true =>
        simp only [↓reduceIte, make2FuelFrom_succ, hnc1, Bool.false_eq_true, Option.isSome_some]
    · rw [hbk1, make2FuelFrom_succ]
      have hnc0 : hasCollision (levelTwoHashes hash (seeds 1 0) [1]) = false := by
        rw [hasCollision_eq_false_iff_nodup]
        · rw [levelTwoHashes_eq_map]; decide
        · intro v hv
          rw [levelTwoHashes_eq_map, List.mem_map] at hv
          obtain ⟨x, _, rfl⟩ := hv
          rw [levelTwoHashes_length]
          exact Nat.mod_lt _ (by decide)
      simp [hnc0]
    · exact absurd hbk2 hne_p
    · exact absurd hbk3 hne_p
  have haux_some := (segMake2AuxFlat_spec hash 0 seeds 0 2 bks hnd_bks hne_bks).2 hall
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp haux_some
  have hflat : (make1Flat hash 1 0 seeds 2 keys).isSome := by
    rw [make1Flat_eq_map]
    have hsh_len : (hist keys.length hs (List.replicate keys.length 1)).length = keys.length :=
      hist_length _ _ _
    rw [hsh_len] at hishape_eq
    rw [hflat_eq, hishape_eq]
    change (Option.map (fun consts ↦ (⟨1, consts⟩ : HashConstruction ℕ))
      (Option.map (fun res ↦ scatter (List.replicate keys.length 0) res.unzip.1 res.unzip.2)
        (segMake2AuxFlat hash 0 seeds 0 2 (bks.map fun p ↦ (p.1, p.2.length))
          (bks.map Prod.snd).flatten))).isSome = true
    rw [hres]
    rfl
  obtain ⟨hc, hhc⟩ := Option.isSome_iff_exists.mp hflat
  have hsort : make1Sortless hash 1 0 seeds 2 keys = some hc := by
    rw [make1Sortless_eq_make1Flat]
    exact hhc
  have hcf := make1Sortless_isCollisionFree hash 1 0 seeds 2 (by simp [keys]) hsort
  exact ⟨hc, hsort, hhc, hcf.1, hcf.2⟩

end Papers.arxiv_2508_11443
