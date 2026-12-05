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

public import Papers.arxiv_2508_11443.TwoLevelConstruction
import Mathlib.Data.List.Perm.Basic

/-!
# Functional and Flattened Two-Level Constructions (`arXiv:2508.11443`, §§2.3--2.4)

Formalizes the functional two-level hash set construction (`main.tex:374-426`) and its flattened
data-parallel derivation (`main.tex:443-594`) from Due, Elsman, and Henriksen (*Towards Efficient
Hash Maps in Functional Array Languages*, `arXiv:2508.11443`).

## Main definitions

* `Papers.arxiv_2508_11443.levelTwoHashes`, `hasCollision`, `make2FuelFrom`, `make1Functional`:
  the functional Level-1 and Level-2 construction (`main.tex:382-419`).
* `Papers.arxiv_2508_11443.segHashEntry`, `segHashesFlat`, `segCollisionsLiteral`,
  `segCollisions`, `segResult`, `segKeys`, `segMake2AuxFlat`, `segMake2Flat`, `make1Flat`:
  the flattened Level-1 and Level-2 construction (`main.tex:447-589`).

## Main results

* `Papers.arxiv_2508_11443.hasCollision_eq_false_iff_nodup`: `collision` returns `false` iff
  the secondary hashes are duplicate-free.
* `Papers.arxiv_2508_11443.make1Functional_isCollisionFree`: every successful run of
  `make1Functional` produces a well-formed, collision-free `HashConstruction`.
* `Papers.arxiv_2508_11443.segCollisionsLiteral_misses_collision`: compiling counterexample
  showing that the literal display equation `let flat = sum shape` at `main.tex:507` misses
  collisions, whereas the repaired `let flat = sum sshape` (`main.tex:512-513`) detects them.
* `Papers.arxiv_2508_11443.segCollisions_segHashesFlat_eq`: lifted collision detection equals
  per-bucket functional `collision ∘ hashes`.
* `Papers.arxiv_2508_11443.make1Flat_eq_make1Functional_on_nonempty`: under coupled per-bucket
  round seeds, `make1Flat` agrees with functional `make_2` on every non-empty bucket and yields a
  well-formed, collision-free `HashConstruction`.
-/

public section

namespace Papers.arxiv_2508_11443

/-! ### Section 2.3: Functional Construction (`main.tex:374-426`) -/

/-- Level-2 hash computation `hashes const keys = map ((mod m^2) ∘ hash const) keys`
(`main.tex:404-406`). -/
def levelTwoHashes {Seed α : Type*} (hash : Seed → α → ℕ) (cs : Seed) (keys : List α) : List ℕ :=
  keys.map fun k ↦ hash cs k % keys.length ^ 2

/-- Level-2 collision detector `collision hashes = (or ∘ map (> 1) ∘ hist m^2 hashes) (rep m 1)`
(`main.tex:409-411`). -/
def hasCollision (hs : List ℕ) : Bool :=
  ((hist (hs.length ^ 2) hs (List.replicate hs.length 1)).map (fun c ↦ decide (1 < c))).any id

/-- Fuel-bounded Level-2 search `make_2` starting at round `t` (`main.tex:415-419`): tests seeds
`stream t, stream (t + 1), ...` and returns the first collision-free seed within `fuel` trials. -/
def make2FuelFrom {Seed α : Type*} (hash : Seed → α → ℕ) (stream : ℕ → Seed) :
    ℕ → ℕ → List α → Option Seed
  | _, 0, _ => none
  | t, fuel + 1, keys =>
    let cs := stream t
    if hasCollision (levelTwoHashes hash cs keys) then
      make2FuelFrom hash stream (t + 1) fuel keys
    else
      some cs

/-- Functional Level-1 construction `make_1` (`main.tex:382-388`): groups keys by Level-1 hash
and maps `make_2` over every bucket. Returns `some hc` when all buckets succeed within `fuel`. -/
def make1Functional {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (keys : List α) : Option (HashConstruction Seed) :=
  let n := keys.length
  let hs := keys.map (levelOneHash hash n const)
  let bks := groupby n hs keys
  let ress := ((List.range n).zip bks).map fun p ↦ make2FuelFrom hash (seeds p.1) 0 fuel p.2
  (ress.mapM id).map fun consts ↦ ⟨const, consts⟩

@[simp]
theorem levelTwoHashes_length {Seed α : Type*} (hash : Seed → α → ℕ) (cs : Seed) (keys : List α) :
    (levelTwoHashes hash cs keys).length = keys.length := by
  simp [levelTwoHashes]

/-- Equation lemma for `levelTwoHashes`. -/
theorem levelTwoHashes_eq_map {Seed α : Type*} (hash : Seed → α → ℕ) (cs : Seed) (keys : List α) :
    levelTwoHashes hash cs keys = keys.map fun k ↦ hash cs k % keys.length ^ 2 := by
  rfl

/-- Step recurrence for `make2FuelFrom`. -/
theorem make2FuelFrom_succ {Seed α : Type*} (hash : Seed → α → ℕ) (stream : ℕ → Seed)
    (t fuel : ℕ) (keys : List α) :
    make2FuelFrom hash stream t (fuel + 1) keys =
      if hasCollision (levelTwoHashes hash (stream t) keys) then
        make2FuelFrom hash stream (t + 1) fuel keys
      else
        some (stream t) := by
  rfl

/-- `hasCollision hs = false` iff `hs` has no duplicates, whenever all entries lie in
`{0, ..., hs.length^2 - 1}`. -/
theorem hasCollision_eq_false_iff_nodup {hs : List ℕ} (hbound : ∀ h ∈ hs, h < hs.length ^ 2) :
    hasCollision hs = false ↔ hs.Nodup := by
  unfold hasCollision
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
  constructor
  · intro hno
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ hs
    · have halt : a < hs.length ^ 2 := hbound a ha
      by_contra hgt
      have h1lt : 1 < hs.count a := by omega
      apply hno
      refine ⟨true, ?_, rfl⟩
      rw [List.mem_map]
      refine ⟨hs.count a, ?_, by simp [h1lt]⟩
      rw [← hist_rep_one_getElem (hs.length ^ 2) hs halt]
      exact List.getElem_mem (by simpa using halt)
    · rw [List.count_eq_zero.mpr ha]
      exact Nat.zero_le 1
  · intro hnd ⟨b, hb, hbid⟩
    rw [id_eq] at hbid
    subst hbid
    rw [List.mem_map] at hb
    obtain ⟨c, hc, h1lt⟩ := hb
    rw [decide_eq_true_eq] at h1lt
    rw [List.mem_iff_getElem] at hc
    obtain ⟨j, hj, hget⟩ := hc
    have hjl : j < hs.length ^ 2 := by simpa using hj
    rw [hist_rep_one_getElem (hs.length ^ 2) hs hjl] at hget
    have hle := List.nodup_iff_count_le_one.mp hnd j
    omega

/-- Any seed returned by `make2FuelFrom` produces collision-free secondary hashes on `keys`. -/
theorem make2FuelFrom_eq_some_no_collision {Seed α : Type*} (hash : Seed → α → ℕ)
    (stream : ℕ → Seed) {t fuel : ℕ} {keys : List α} {cs : Seed}
    (h : make2FuelFrom hash stream t fuel keys = some cs) :
    hasCollision (levelTwoHashes hash cs keys) = false := by
  induction fuel generalizing t with
  | zero => simp [make2FuelFrom] at h
  | succ fuel ih =>
    simp only [make2FuelFrom] at h
    split at h
    · exact ih h
    · rename_i hnc
      have hcs : stream t = cs := Option.some.inj h
      subst hcs
      exact Bool.eq_false_iff.mpr hnc

/-- Any seed returned by `make2FuelFrom` makes `k ↦ hash cs k % keys.length ^ 2` injective on
`keys`. -/
theorem make2FuelFrom_eq_some_injOn {Seed α : Type*} (hash : Seed → α → ℕ)
    (stream : ℕ → Seed) {t fuel : ℕ} {keys : List α} {cs : Seed}
    (h : make2FuelFrom hash stream t fuel keys = some cs) :
    Set.InjOn (fun k ↦ hash cs k % keys.length ^ 2) {k | k ∈ keys} := by
  have hnc := make2FuelFrom_eq_some_no_collision hash stream h
  have hbound : ∀ v ∈ levelTwoHashes hash cs keys,
      v < (levelTwoHashes hash cs keys).length ^ 2 := by
    intro v hv
    rw [levelTwoHashes_length]
    rcases List.mem_map.mp hv with ⟨k, hk, rfl⟩
    exact Nat.mod_lt _ (Nat.pow_pos (List.length_pos_of_mem hk))
  have hnodup_map : (keys.map fun k ↦ hash cs k % keys.length ^ 2).Nodup :=
    (hasCollision_eq_false_iff_nodup hbound).mp hnc
  intro x hx y hy hxy
  exact List.inj_on_of_nodup_map hnodup_map hx hy hxy

private theorem list_mapM_id_eq_some_iff {α : Type*} (xs : List (Option α)) (ys : List α) :
    xs.mapM id = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind]
      change none = some ys ↔ none :: xs = ys.map some
      constructor
      · intro h
        cases h
      · intro h
        cases ys <;> simp at h
    | some a =>
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some]
      cases hrec : xs.mapM id with
      | none =>
        simp only [Option.bind_none, reduceCtorEq, false_iff]
        intro h
        cases ys with
        | nil => simp at h
        | cons b bs =>
          simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
          have h1 := (ih bs).mpr h.2
          rw [hrec] at h1
          cases h1
      | some zs =>
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq]
        have hzs := (ih zs).mp hrec
        constructor
        · rintro rfl
          simp [hzs]
        · intro h
          cases ys with
          | nil => simp at h
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
            rcases h with ⟨rfl, hbs⟩
            have hzb : zs = bs :=
              List.map_injective_iff.mpr (Option.some_injective α) (hzs.symm.trans hbs)
            rw [hzb]

/-- **Correctness of functional `make_1` (`main.tex:382-421`)**: every construction returned by
`make1Functional` on a non-empty key list is well-formed and collision-free. -/
theorem make1Functional_isCollisionFree {Seed α : Type*} [DecidableEq α] (hash : Seed → α → ℕ)
    (const : Seed) (seeds : ℕ → ℕ → Seed) (fuel : ℕ) {keys : List α} (hne : keys ≠ [])
    {hc : HashConstruction Seed} (h : make1Functional hash const seeds fuel keys = some hc) :
    IsWellFormed hash keys hc ∧ IsCollisionFree hash keys hc := by
  refine ⟨isWellFormed_of_nonempty hash hc, ?_⟩
  unfold make1Functional at h
  dsimp only at h
  set hs := keys.map (levelOneHash hash keys.length const)
  set bks := groupby keys.length hs keys
  cases hmap : ((((List.range keys.length).zip bks).map
      fun p ↦ make2FuelFrom hash (seeds p.1) 0 fuel p.2).mapM id) with
  | none => simp [hmap] at h
  | some consts =>
    rw [hmap, Option.map_some, Option.some.injEq] at h
    subst h
    have heq := (list_mapM_id_eq_some_iff _ consts).mp hmap
    have hlen_consts : consts.length = keys.length := by
      have h1 := congrArg List.length heq
      simp only [List.length_map, List.length_zip, List.length_range, bks, groupby_length,
        min_self] at h1
      exact h1.symm
    rw [isCollisionFree_iff_secondary_injOn hash hne]
    intro j hj
    have hj_c : j < consts.length := hlen_consts.symm ▸ hj
    have hj_lhs : j < (((List.range keys.length).zip bks).map
        fun p ↦ make2FuelFrom hash (seeds p.1) 0 fuel p.2).length := by
      simp [bks, hj]
    have hres_j : make2FuelFrom hash (seeds j) 0 fuel (bks[j]'(by simpa [bks] using hj)) =
        some consts[j] := by
      have hget : ((((List.range keys.length).zip bks).map
          fun p ↦ make2FuelFrom hash (seeds p.1) 0 fuel p.2))[j]'hj_lhs =
          (consts.map some)[j]'(by simpa using hj_c) := by
        simp only [heq]
      simpa [bks] using hget
    have hinj := make2FuelFrom_eq_some_injOn hash (seeds j) hres_j
    have hbk_len : (bks[j]'(by simpa [bks] using hj)).length = hs.count j := by
      have hm := groupby_map_length_eq_hist keys.length hs keys (by simp [hs])
      have hget : (bks.map List.length)[j]'(by simp [bks, hj]) =
          (hist keys.length hs (List.replicate keys.length 1))[j]'(by simp [hj]) := by
        simp only [bks, hm]
      rw [List.getElem_map] at hget
      have hlen_hs : hs.length = keys.length := by simp [hs]
      rw [hget]
      simpa only [← hlen_hs] using hist_rep_one_getElem keys.length hs hj
    have hsh_eq : (levelOneShape hash const keys)[j]'(by simpa using hj) =
        (bks[j]'(by simpa [bks] using hj)).length ^ 2 := by
      rw [levelOneShape_getElem hash const keys hj, hbk_len]
    have hconst_getD : consts.getD j const = consts[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_c, Option.getD_some]
    intro x hx y hy hxy
    have hx_bk : x ∈ bks[j]'(by simpa [bks] using hj) := by
      rw [mem_groupby_getElem _ _ _ (by simp [hs]) hj]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx.1
      exact ⟨i, hi, by simpa [hs] using hx.2, rfl⟩
    have hy_bk : y ∈ bks[j]'(by simpa [bks] using hj) := by
      rw [mem_groupby_getElem _ _ _ (by simp [hs]) hj]
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy.1
      exact ⟨i, hi, by simpa [hs] using hy.2, rfl⟩
    simp only [hconst_getD, hsh_eq] at hxy
    exact hinj hx_bk hy_bk hxy

/-! ### Section 2.4: Flattened Construction (`main.tex:443-594`) -/

/-- Per-element segmented hash evaluation helper shared by flattened `seghashes`
(`main.tex:485-493`) and sortless `seghashes` (`main.tex:621-627`). -/
def segHashEntry {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (shape : List ℕ) (consts : List Seed) (p : ℕ × α) : ℕ :=
  let offsets := presum (shape.map (· ^ 2))
  let j := p.1
  offsets.getD j 0 + hash (consts.getD j defaultSeed) p.2 % (shape.getD j 0) ^ 2

/-- Flattened `seghashes` (`main.tex:485-493`): pairs each key with its segment index via
`repiota shape` and hashes it into its segment's squared block offset. -/
def segHashesFlat {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (shape : List ℕ) (consts : List Seed) (keys : List α) : List ℕ :=
  ((repiota shape).zip keys).map (segHashEntry hash defaultSeed shape consts)

/-- Literal display equation for `segcollisions` at `main.tex:505-510`, which mistakenly writes
`let flat = sum shape` instead of `let flat = sum sshape`. -/
def segCollisionsLiteral (shape : List ℕ) (hashes : List ℕ) : List Bool :=
  let sshape := shape.map (· ^ 2)
  let flat := shape.sum
  let counts := hist flat hashes (List.replicate hashes.length 1)
  segor sshape (counts.map fun c ↦ decide (1 < c))

/-- Repaired `segcollisions` (`main.tex:505-518`), using `let flat = sum sshape` as explicitly
described in the accompanying prose (`main.tex:512-513`: "by squaring every element of shape and
summing it"). -/
def segCollisions (shape : List ℕ) (hashes : List ℕ) : List Bool :=
  let sshape := shape.map (· ^ 2)
  let flat := sshape.sum
  let counts := hist flat hashes (List.replicate hashes.length 1)
  segor sshape (counts.map fun c ↦ decide (1 < c))

@[simp]
theorem segCollisions_length (shape : List ℕ) (hashes : List ℕ) :
    (segCollisions shape hashes).length = shape.length := by
  simp [segCollisions]

/-- **Counterexample to literal `segcollisions` (`main.tex:507`)**: with `shape = [2]` (one bucket
of 2 keys, squared block size `4`) and colliding secondary hashes `[2, 2]` (valid indices `< 4`),
the literal equation `flat = sum shape = 2` drops indices `≥ 2` from `hist 2 [2, 2] [1, 1]` and
falsely reports `[false]`, whereas repaired `segCollisions` correctly reports `[true]`. -/
theorem segCollisionsLiteral_misses_collision :
    segCollisionsLiteral [2] [2, 2] = [false] ∧ segCollisions [2] [2, 2] = [true] := by
  have hsum2 : ([2] : List ℕ).sum = 2 := rfl
  have hsum4 : (([2] : List ℕ).map (· ^ 2)).sum = 4 := rfl
  constructor
  · apply List.ext_getElem (by simp [segCollisionsLiteral])
    intro j hj₁ hj₂
    have hj0 : j = 0 := by simp [segCollisionsLiteral] at hj₁; omega
    subst hj0
    simp only [segCollisionsLiteral, hsum2, List.getElem_cons_zero]
    rw [Bool.eq_false_iff, ne_eq, segor_getElem_eq_true_iff _ _ (by simp)]
    rintro ⟨r, _, hflat, hbs⟩
    simp only [List.length_map, hist_length] at hflat
    have hp0 : (presum (List.map (· ^ 2) [2]))[0]'(by simp) = 0 := presum_getElem_zero _ (by simp)
    simp only [hp0, Nat.zero_add] at hflat hbs
    simp only [List.getElem_map, decide_eq_true_eq] at hbs
    rw [hist_rep_one_getElem 2 [2, 2] hflat] at hbs
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl <;> simp at hbs
  · apply List.ext_getElem (by simp [segCollisions])
    intro j hj₁ hj₂
    have hj0 : j = 0 := by simp [segCollisions] at hj₁; omega
    subst hj0
    simp only [segCollisions, hsum4, List.getElem_cons_zero]
    rw [segor_getElem_eq_true_iff _ _ (by simp)]
    have hp0 : (presum (List.map (· ^ 2) [2]))[0]'(by simp) = 0 := presum_getElem_zero _ (by simp)
    refine ⟨2, by simp, ?_, ?_⟩
    · simp
    · simp only [hp0, Nat.zero_add, List.getElem_map, decide_eq_true_eq]
      rw [hist_rep_one_getElem 4 [2, 2] (by omega)]
      decide

/-- `segresult` (`main.tex:536-545`): partitions active subarrays into still-colliding `(ishape')`
and completed `(iconsts')`. -/
def segResult {Seed : Type*} (ishape : List (ℕ × ℕ)) (consts : List Seed)
    (collisions : List Bool) : List (ℕ × ℕ) × List (ℕ × Seed) :=
  let is := ishape.map Prod.fst
  let iconsts := is.zip consts
  let (notdone, done) := (List.range ishape.length).partition fun i ↦ collisions.getD i false
  let iconsts' := done.filterMap fun i ↦ iconsts[i]?
  let ishape' := notdone.filterMap fun i ↦ ishape[i]?
  (ishape', iconsts')

/-- `segkeys` (`main.tex:556-561`): filters out keys belonging to collision-free subarrays. -/
def segKeys {α : Type*} (shape : List ℕ) (collisions : List Bool) (keys : List α) : List α :=
  let ii₂ := repiota shape
  let colkeys := ii₂.map fun i ↦ collisions.getD i false
  ((colkeys.zip keys).filter Prod.fst).map Prod.snd

/-- Flattened recursive worker `segmake'_2` (`main.tex:567-577`, repairing the `auxiliary`
self-call name and argument-order typo at `main.tex:576`). -/
def segMake2AuxFlat {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) :
    ℕ → ℕ → List (ℕ × ℕ) → List α → Option (List (ℕ × Seed))
  | _, _, _, [] => some []
  | _, 0, _, _ :: _ => none
  | t, fuel + 1, ishape, keys@(_ :: _) =>
    let shape := ishape.map Prod.snd
    let consts := ishape.map fun p ↦ seeds p.1 t
    let hashes := segHashesFlat hash defaultSeed shape consts keys
    let collisions := segCollisions shape hashes
    let (ishape', iconsts') := segResult ishape consts collisions
    let keys' := segKeys shape collisions keys
    (segMake2AuxFlat hash defaultSeed seeds (t + 1) fuel ishape' keys').map (iconsts' ++ ·)

/-- Flattened `segmake_2` (`main.tex:584-589`, repairing the `skeys` parameter typo at
`main.tex:587`). -/
def segMake2Flat {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (shape : List ℕ) (keys : List α) :
    Option (List Seed) :=
  let n := shape.length
  let ishape := ((List.range n).zip shape).filter fun p ↦ p.2 != 0
  (segMake2AuxFlat hash defaultSeed seeds 0 fuel ishape keys).map fun res ↦
    let (is, consts) := res.unzip
    scatter (List.replicate n defaultSeed) is consts

/-- Flattened Level-1 construction `make_1` (`main.tex:447-454`). -/
def make1Flat {Seed α : Type*} (hash : Seed → α → ℕ) (const defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (keys : List α) : Option (HashConstruction Seed) :=
  let n := keys.length
  let hashes := keys.map (levelOneHash hash n const)
  let skeys := dpSort (hashes.zip keys)
  let shape := hist n hashes (List.replicate n 1)
  (segMake2Flat hash defaultSeed seeds fuel shape skeys).map fun consts ↦ ⟨const, consts⟩

/-! ### Equivalence Proofs: Functional ↔ Flattened -/

private theorem segHashesFlat_eq_flatten_shifted {Seed α : Type*} (hash : Seed → α → ℕ)
    (defaultSeed : Seed) (bks : List (List α)) (consts : List Seed) :
    let shape := bks.map List.length
    let offs := presum (shape.map (· ^ 2))
    segHashesFlat hash defaultSeed shape consts bks.flatten =
      ((List.range bks.length).map fun j ↦
        (levelTwoHashes hash (consts.getD j defaultSeed) (bks.getD j [])).map
          (offs.getD j 0 + ·)).flatten := by
  intro shape offs
  have hrepiota_len : (repiota shape).length = bks.flatten.length := by
    rw [repiota_length, List.length_flatten]
  have hrhs_lens : (((List.range bks.length).map fun j ↦
      (levelTwoHashes hash (consts.getD j defaultSeed) (bks.getD j [])).map
        (offs.getD j 0 + ·)).map List.length) = shape := by
    apply List.ext_getElem (by simp [shape])
    intro j hj₁ hj₂
    have hjb : j < bks.length := by simpa [shape] using hj₂
    simp only [List.getElem_map, List.getElem_range, List.length_map, levelTwoHashes_length,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some, shape]
  apply List.ext_getElem
  · simp only [segHashesFlat, List.length_map, List.length_zip, hrepiota_len, min_self,
      List.length_flatten, hrhs_lens, shape]
  · intro i hi₁ hi₂
    have hi_sum : i < shape.sum := by
      simpa [segHashesFlat, hrepiota_len, List.length_flatten, shape] using hi₁
    obtain ⟨j, hj, r, hr, rfl⟩ := exists_segment_of_lt_sum shape hi_sum
    have hjb : j < bks.length := by simpa [shape] using hj
    have hrb : r < bks[j].length := by simpa [shape] using hr
    have hrep := repiota_getElem_segment shape hj hr
    have hflat := flatten_getElem_segment bks hjb hrb
    have hrhs_seg := flatten_getElem_segment ((List.range bks.length).map fun j ↦
      (levelTwoHashes hash (consts.getD j defaultSeed) (bks.getD j [])).map
        (offs.getD j 0 + ·)) (by simpa using hjb) (by
          simp only [List.getElem_map, List.getElem_range, List.length_map, levelTwoHashes_length,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some]
          exact hrb)
    have hpos_eq : (presum (((List.range bks.length).map fun j ↦
        (levelTwoHashes hash (consts.getD j defaultSeed) (bks.getD j [])).map
          (offs.getD j 0 + ·)).map List.length))[j]'(by simp [hjb]) =
        (presum shape)[j]'(by simpa using hj) := by
      simp only [hrhs_lens]
    have hget_rhs : (((List.range bks.length).map fun j ↦
        (levelTwoHashes hash (consts.getD j defaultSeed) (bks.getD j [])).map
          (offs.getD j 0 + ·)).flatten)[(presum shape)[j]'(by simpa using hj) + r]'hi₂ =
        offs.getD j 0 + hash (consts.getD j defaultSeed) bks[j][r] % bks[j].length ^ 2 := by
      simp only [← hpos_eq]
      rw [hrhs_seg]
      simp only [List.getElem_map, List.getElem_range, levelTwoHashes, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hjb, Option.getD_some]
    rw [hget_rhs]
    simp only [segHashesFlat, List.getElem_map, List.getElem_zip, hrep, hflat, segHashEntry,
      offs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      shape, List.getElem_map]

private theorem count_segHashesFlat_eq {Seed α : Type*} (hash : Seed → α → ℕ)
    (defaultSeed : Seed) (bks : List (List α)) (consts : List Seed)
    {j r : ℕ} (hj : j < bks.length) (hr : r < bks[j].length ^ 2) :
    let shape := bks.map List.length
    let sshape := shape.map (· ^ 2)
    (segHashesFlat hash defaultSeed shape consts bks.flatten).count
        ((presum sshape)[j]'(by simp [sshape, shape, hj]) + r) =
      (levelTwoHashes hash (consts.getD j defaultSeed) bks[j]).count r := by
  intro shape sshape
  rw [segHashesFlat_eq_flatten_shifted hash defaultSeed bks consts]
  set segs := (List.range bks.length).map fun m ↦
    (levelTwoHashes hash (consts.getD m defaultSeed) (bks.getD m [])).map
      ((presum sshape).getD m 0 + ·)
  set target := (presum sshape)[j]'(by simp [sshape, shape, hj]) + r
  have hdisj : ∀ (m : ℕ) (hm : m < bks.length), m ≠ j → target ∉ segs[m]'(by simp [segs, hm]) := by
    intro m hm hmj hmem
    simp only [segs, List.getElem_map, List.getElem_range, List.mem_map, levelTwoHashes] at hmem
    obtain ⟨v, ⟨k, hk, rfl⟩, hv⟩ := hmem
    have hbk_m : bks.getD m [] = bks[m] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    rw [hbk_m] at hk hv
    have hpos_m : 0 < bks[m].length ^ 2 := Nat.pow_pos (List.length_pos_of_mem hk)
    have hmod : hash (consts.getD m defaultSeed) k % bks[m].length ^ 2 < bks[m].length ^ 2 :=
      Nat.mod_lt _ hpos_m
    have hm_s : m < sshape.length := by simp [sshape, shape, hm]
    have hj_s : j < sshape.length := by simp [sshape, shape, hj]
    have hget_off_m : (presum sshape).getD m 0 = (presum sshape)[m]'(by simpa using hm_s) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hm_s),
        Option.getD_some]
    rw [hget_off_m] at hv
    dsimp only [target] at hv
    rcases lt_or_gt_of_ne hmj with hlt | hgt
    · have hle := presum_getElem_add_le_of_lt sshape hlt hj_s
      have hsm : sshape[m]'hm_s = bks[m].length ^ 2 := by simp [sshape, shape]
      rw [hsm] at hle
      omega
    · have hle := presum_getElem_add_le_of_lt sshape hgt hm_s
      have hsj : sshape[j]'hj_s = bks[j].length ^ 2 := by simp [sshape, shape]
      rw [hsj] at hle
      have hge : (presum sshape)[j]'(by simpa using hj_s) + bks[j].length ^ 2 ≤
          (presum sshape)[m]'(by simpa using hm_s) +
            hash (consts.getD m defaultSeed) k % bks[m].length ^ 2 :=
        le_trans hle (Nat.le_add_right _ _)
      rw [hv] at hge
      omega
  have hcount_flatten : segs.flatten.count target = (segs.map fun s ↦ s.count target).sum := by
    clear hdisj
    induction segs with
    | nil => simp
    | cons s ss ih => simp [List.count_append, ih]
  rw [hcount_flatten]
  have hsum_single : ∀ (l : List (List ℕ)) (idx : ℕ) (hidx : idx < l.length),
      (∀ (m : ℕ) (hm : m < l.length), m ≠ idx → target ∉ l[m]'hm) →
      (l.map fun s ↦ s.count target).sum = (l[idx]'hidx).count target := by
    intro l
    induction l with
    | nil => intro idx hidx; cases hidx
    | cons s ss ih =>
      intro idx hidx hdisj'
      cases idx with
      | zero =>
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero]
        have hrest : (ss.map fun u ↦ u.count target).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro c hc
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hu
          have hnot := hdisj' (m + 1) (Nat.succ_lt_succ hm) (Nat.succ_ne_zero m)
          exact List.count_eq_zero.mpr (by simpa using hnot)
        omega
      | succ idx =>
        simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have h0 : s.count target = 0 :=
          List.count_eq_zero.mpr (by
            simpa using hdisj' 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero idx).symm)
        rw [h0, Nat.zero_add]
        exact ih idx (Nat.lt_of_succ_lt_succ hidx) fun m hm hmi ↦ by
          simpa using hdisj' (m + 1) (Nat.succ_lt_succ hm) (by omega)
  rw [hsum_single segs j (by simp [segs, hj])
    (fun m hm hmj ↦ hdisj m (by simpa [segs] using hm) hmj)]
  have hj_s : j < sshape.length := by simp [sshape, shape, hj]
  have hget_off_j : (presum sshape).getD j 0 = (presum sshape)[j]'(by simpa using hj_s) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hj_s), Option.getD_some]
  have hget_bk_j : bks.getD j [] = bks[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [segs, List.getElem_map, List.getElem_range, hget_off_j, hget_bk_j]
  exact List.count_map_of_injective _ _ (fun _ _ h ↦ Nat.add_left_cancel h) _

/-- **Lifted collision-detection correctness (`main.tex:505-518`)**: `segCollisions` on
`segHashesFlat` produces the exact elementwise `hasCollision` results of the functional
`collision ∘ hashes` per bucket. -/
theorem segCollisions_segHashesFlat_eq {Seed α : Type*} (hash : Seed → α → ℕ)
    (defaultSeed : Seed) (bks : List (List α)) (consts : List Seed)
    (hlen : consts.length = bks.length) :
    segCollisions (bks.map List.length)
        (segHashesFlat hash defaultSeed (bks.map List.length) consts bks.flatten) =
      (consts.zip bks).map fun p ↦ hasCollision (levelTwoHashes hash p.1 p.2) := by
  set shape := bks.map List.length
  set sshape := shape.map (· ^ 2)
  apply List.ext_getElem
  · simp [segCollisions, shape, hlen]
  · intro j hj₁ hj₂
    have hjb : j < bks.length := by simpa [segCollisions, shape] using hj₁
    have hjs : j < sshape.length := by simp [sshape, shape, hjb]
    rw [Bool.eq_iff_iff]
    simp only [segCollisions, List.getElem_map, List.getElem_zip]
    rw [segor_getElem_eq_true_iff sshape _ hjs]
    have hc_getD : consts.getD j defaultSeed = consts[j]'(hlen.symm ▸ hjb) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen.symm ▸ hjb), Option.getD_some]
    unfold hasCollision
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r, hr, hflat, hbs⟩
      have hrb : r < bks[j].length ^ 2 := by simpa [sshape, shape] using hr
      simp only [List.length_map, hist_length] at hflat
      simp only [List.getElem_map, decide_eq_true_eq] at hbs
      rw [hist_rep_one_getElem sshape.sum _ hflat,
        count_segHashesFlat_eq hash defaultSeed bks consts hjb hrb, hc_getD] at hbs
      refine ⟨true, ?_, rfl⟩
      rw [List.mem_map]
      refine ⟨(levelTwoHashes hash (consts[j]'(hlen.symm ▸ hjb)) bks[j]).count r, ?_, by simp [hbs]⟩
      have hr' : r < (levelTwoHashes hash (consts[j]'(hlen.symm ▸ hjb)) bks[j]).length ^ 2 := by
        simpa using hrb
      rw [← hist_rep_one_getElem _ _ hr']
      exact List.getElem_mem (by simpa using hr')
    · rintro ⟨b, hb, hbid⟩
      rw [id_eq] at hbid
      subst hbid
      rw [List.mem_map] at hb
      obtain ⟨c, hc, h1lt⟩ := hb
      rw [decide_eq_true_eq] at h1lt
      rw [List.mem_iff_getElem] at hc
      obtain ⟨r, hr, hget⟩ := hc
      have hrb : r < bks[j].length ^ 2 := by simpa using hr
      rw [hist_rep_one_getElem _ _ (by simpa using hrb)] at hget
      have hflat : (presum sshape)[j]'(by simpa using hjs) + r < sshape.sum := by
        have hle := presum_getElem_add_le_sum sshape hjs
        have hsj : sshape[j]'hjs = bks[j].length ^ 2 := by simp [sshape, shape]
        rw [hsj] at hle
        omega
      refine ⟨r, by simpa [sshape, shape] using hrb, by simpa using hflat, ?_⟩
      simp only [List.getElem_map, decide_eq_true_eq]
      rw [hist_rep_one_getElem sshape.sum _ hflat,
        count_segHashesFlat_eq hash defaultSeed bks consts hjb hrb, hc_getD, hget]
      exact h1lt

/-- Helper: filtering `List.range xs.length` by `p` and looking up `xs[i]?` equals zipping
`List.range xs.length` with `xs`, filtering by `p q.1`, and projecting `.2`. -/
theorem filterMap_getElem?_range {α : Type*} (xs : List α) (p : ℕ → Bool) :
    ((List.range xs.length).filter p).filterMap (fun i ↦ xs[i]?) =
      (((List.range xs.length).zip xs).filter fun q ↦ p q.1).map Prod.snd := by
  have haux : ∀ (k : ℕ) (ys : List α),
      ((List.range' k ys.length).filter p).filterMap (fun i ↦ ys[i - k]?) =
        (((List.range' k ys.length).zip ys).filter fun q ↦ p q.1).map Prod.snd := by
    intro k ys
    induction ys generalizing k with
    | nil => simp
    | cons y ys ih =>
      simp only [List.length_cons, List.range'_succ, List.filter_cons, List.zip_cons_cons]
      have hsub : ∀ i ∈ (List.range' (k + 1) ys.length).filter p,
          (y :: ys)[i - k]? = ys[i - (k + 1)]? := by
        intro i hi
        have hmem := (List.mem_filter.mp hi).1
        rw [List.mem_range'] at hmem
        have hpos : i - k = (i - (k + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
      cases hpk : p k with
      | true =>
        simp only [↓reduceIte, List.filterMap_cons, Nat.sub_self, List.getElem?_cons_zero,
          List.map_cons]
        congr 1
        rw [List.filterMap_congr hsub, ih (k + 1)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_congr hsub, ih (k + 1)]
  simpa [List.range_eq_range'] using haux 0 xs

private theorem range_zip_filter_snd {α : Type*} (xs : List α) (p : α → Bool) :
    (((List.range xs.length).zip xs).filter fun q ↦ p q.2).map Prod.snd = xs.filter p := by
  have haux : ∀ (k : ℕ) (ys : List α),
      (((List.range' k ys.length).zip ys).filter fun q ↦ p q.2).map Prod.snd = ys.filter p := by
    intro k ys
    induction ys generalizing k with
    | nil => simp
    | cons y ys ih =>
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
      cases p y <;> simp [ih (k + 1)]
  simpa [List.range_eq_range'] using haux 0 xs

private theorem segResult_eq_filter {Seed α : Type*} (bks : List (ℕ × List α))
    (f : (ℕ × List α) → Seed) (col : (ℕ × List α) → Bool) :
    let ishape := bks.map fun p ↦ (p.1, p.2.length)
    let consts := bks.map f
    let collisions := bks.map col
    segResult ishape consts collisions =
      ((bks.filter col).map fun p ↦ (p.1, p.2.length),
        (bks.filter fun p ↦ !col p).map fun p ↦ (p.1, f p)) := by
  intro ishape consts collisions
  unfold segResult
  simp only [List.partition_eq_filter_filter, Prod.mk.injEq]
  have hlen_ish : ishape.length = bks.length := by simp [ishape]
  have hlen_ic : ((ishape.map Prod.fst).zip consts).length = bks.length := by
    simp [ishape, consts]
  have hcol_at : ∀ q ∈ (List.range bks.length).zip bks, collisions.getD q.1 false = col q.2 := by
    intro q hq
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < bks.length := by simpa using hi
    have hq1 : q.1 = i := by simpa [List.getElem_zip] using (congrArg Prod.fst hget).symm
    have hq2 : q.2 = bks[i]'hi' := by simpa [List.getElem_zip] using (congrArg Prod.snd hget).symm
    rw [hq1, hq2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [collisions] using hi'), Option.getD_some]
    simp [collisions]
  have hnot : ((List.range ishape.length).filter fun i ↦ collisions.getD i false).filterMap
      (fun i ↦ ishape[i]?) = (bks.filter col).map fun p ↦ (p.1, p.2.length) := by
    rw [filterMap_getElem?_range]
    have h1 : (List.range ishape.length).zip ishape =
        ((List.range bks.length).zip bks).map fun q ↦ (q.1, (q.2.1, q.2.2.length)) := by
      apply List.ext_getElem (by simp [ishape])
      intro i hi₁ hi₂
      simp [ishape]
    rw [h1, List.filter_map]
    have hfil : ((List.range bks.length).zip bks).filter
        ((fun q : ℕ × (ℕ × ℕ) ↦ collisions.getD q.1 false) ∘
          fun q ↦ (q.1, (q.2.1, q.2.2.length))) =
        ((List.range bks.length).zip bks).filter fun q ↦ col q.2 :=
      List.filter_congr fun q hq ↦ by simpa [Function.comp_apply] using hcol_at q hq
    rw [hfil, List.map_map, ← range_zip_filter_snd bks col, List.map_map]
    rfl
  have hdone : ((List.range ishape.length).filter fun i ↦ !collisions.getD i false).filterMap
      (fun i ↦ ((ishape.map Prod.fst).zip consts)[i]?) =
      (bks.filter fun p ↦ !col p).map fun p ↦ (p.1, f p) := by
    have hlen_eq : ishape.length = ((ishape.map Prod.fst).zip consts).length := by
      rw [hlen_ish, hlen_ic]
    rw [hlen_eq, filterMap_getElem?_range]
    have h1 : (List.range ((ishape.map Prod.fst).zip consts).length).zip
        ((ishape.map Prod.fst).zip consts) =
        ((List.range bks.length).zip bks).map fun q ↦ (q.1, (q.2.1, f q.2)) := by
      apply List.ext_getElem (by simp [ishape, consts])
      intro i hi₁ hi₂
      simp [ishape, consts]
    rw [h1, List.filter_map]
    have hfil : ((List.range bks.length).zip bks).filter
        ((fun q : ℕ × (ℕ × Seed) ↦ !collisions.getD q.1 false) ∘
          fun q ↦ (q.1, (q.2.1, f q.2))) =
        ((List.range bks.length).zip bks).filter fun q ↦ !col q.2 :=
      List.filter_congr fun q hq ↦ by
        simp only [Function.comp_apply]
        rw [hcol_at q hq]
    rw [hfil, List.map_map, ← range_zip_filter_snd bks (fun p ↦ !col p), List.map_map]
    rfl
  exact ⟨hnot, hdone⟩

private theorem segKeys_flatten_eq {α : Type*} (bks : List (List α)) (collisions : List Bool)
    (hlen : collisions.length = bks.length) :
    segKeys (bks.map List.length) collisions bks.flatten =
      (((bks.zip collisions).filter Prod.snd).map Prod.fst).flatten := by
  have haux : ∀ (k : ℕ) (ys : List (List α)) (cs : List Bool),
      cs.length = ys.length →
      ((((((List.range' k ys.length).zip (ys.map List.length)).flatMap
            fun p ↦ List.replicate p.2 p.1).map fun i ↦ cs.getD (i - k) false).zip
            ys.flatten).filter Prod.fst).map Prod.snd =
        (((ys.zip cs).filter Prod.snd).map Prod.fst).flatten := by
    intro k ys
    induction ys generalizing k with
    | nil =>
      intro cs hcs
      cases cs <;> simp_all
    | cons y ys ih =>
      intro cs hcs
      cases cs with
      | nil => simp at hcs
      | cons c cs =>
        simp only [List.length_cons, Nat.succ.injEq] at hcs
        have hrep : (((List.range' k (ys.length + 1)).zip (y.length :: ys.map List.length)).flatMap
            fun p ↦ List.replicate p.2 p.1) =
            List.replicate y.length k ++
              (((List.range' (k + 1) ys.length).zip (ys.map List.length)).flatMap
                fun p ↦ List.replicate p.2 p.1) := by
          simp [List.range'_succ]
        have hlen1 : ((List.replicate y.length k).map fun i ↦ (c :: cs).getD (i - k) false).length =
            y.length := by simp
        simp only [List.length_cons, List.map_cons, hrep, List.map_append, List.flatten_cons,
          List.zip_append hlen1, List.filter_append, List.map_append, List.zip_cons_cons,
          List.filter_cons]
        have htail_map : (((List.range' (k + 1) ys.length).zip (ys.map List.length)).flatMap
            fun p ↦ List.replicate p.2 p.1).map (fun i ↦ (c :: cs).getD (i - k) false) =
            (((List.range' (k + 1) ys.length).zip (ys.map List.length)).flatMap
              fun p ↦ List.replicate p.2 p.1).map (fun i ↦ cs.getD (i - (k + 1)) false) := by
          apply List.map_congr_left
          intro i hi
          rw [List.mem_flatMap] at hi
          obtain ⟨p, hp, hpi⟩ := hi
          have hp1 := (List.of_mem_zip hp).1
          rw [List.mem_range'] at hp1
          have hi_eq : i = p.1 := (List.mem_replicate.mp hpi).2
          have hsub : i - k = (i - (k + 1)) + 1 := by omega
          simp [hsub]
        rw [htail_map, ih (k + 1) cs hcs]
        have hhead : ((((List.replicate y.length k).map
            fun i ↦ (c :: cs).getD (i - k) false).zip y).filter Prod.fst).map Prod.snd =
            if c then y else [] := by
          simp only [List.map_replicate, Nat.sub_self, List.getD_cons_zero]
          cases c with
          | true =>
            have h1 : ((List.replicate y.length true).zip y).filter Prod.fst =
                (List.replicate y.length true).zip y := by
              rw [List.filter_eq_self]
              intro q hq
              exact (List.mem_replicate.mp (List.of_mem_zip hq).1).2
            rw [h1]
            exact List.map_snd_zip (by simp)
          | false =>
            have h1 : ((List.replicate y.length false).zip y).filter Prod.fst = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq
              simp [(List.mem_replicate.mp (List.of_mem_zip hq).1).2]
            rw [h1]
            simp
        rw [hhead]
        cases c <;> simp
  unfold segKeys
  rw [repiota_eq_flatMap]
  simpa [List.range_eq_range'] using haux 0 bks collisions hlen

/-- Core induction coupling flattened `segMake2AuxFlat` to per-bucket functional `make2FuelFrom`. -/
theorem segMake2AuxFlat_spec {Seed α : Type*} (hash : Seed → α → ℕ)
    (defaultSeed : Seed) (seeds : ℕ → ℕ → Seed) (t fuel : ℕ) (bks : List (ℕ × List α))
    (hnd : (bks.map Prod.fst).Nodup) (hne : ∀ p ∈ bks, p.2 ≠ []) :
    let ishape := bks.map fun p ↦ (p.1, p.2.length)
    let keys := (bks.map Prod.snd).flatten
    (∀ res, segMake2AuxFlat hash defaultSeed seeds t fuel ishape keys = some res →
      (res.map Prod.fst).Nodup ∧
      (∀ j, j ∈ res.map Prod.fst ↔ j ∈ bks.map Prod.fst) ∧
      (∀ p ∈ bks, ∀ cs, (p.1, cs) ∈ res → make2FuelFrom hash (seeds p.1) t fuel p.2 = some cs)) ∧
    ((∀ p ∈ bks, (make2FuelFrom hash (seeds p.1) t fuel p.2).isSome) →
      (segMake2AuxFlat hash defaultSeed seeds t fuel ishape keys).isSome) := by
  induction fuel generalizing t bks with
  | zero =>
    cases bks with
    | nil => simp [segMake2AuxFlat]
    | cons p ps =>
      have hne_keys : ((p :: ps).map Prod.snd).flatten ≠ [] := by
        simp [hne p List.mem_cons_self]
      cases hfl : ((p :: ps).map Prod.snd).flatten with
      | nil => exact absurd hfl hne_keys
      | cons k ks =>
        constructor
        · intro res hres
          simp [segMake2AuxFlat] at hres
        · intro hall
          have hp := hall p List.mem_cons_self
          simp [make2FuelFrom] at hp
  | succ fuel ih =>
    cases bks with
    | nil => simp [segMake2AuxFlat]
    | cons p ps =>
      set bks := p :: ps
      set ishape := bks.map fun q ↦ (q.1, q.2.length)
      set keys := (bks.map Prod.snd).flatten
      have hne_keys : keys ≠ [] := by
        simp [keys, bks, hne p List.mem_cons_self]
      cases hfl : keys with
      | nil => exact absurd hfl hne_keys
      | cons k₀ ks₀ =>
        set shape := ishape.map Prod.snd
        set consts := ishape.map fun q ↦ seeds q.1 t
        have hshape_eq : shape = (bks.map Prod.snd).map List.length := by
          simp [shape, ishape]
        have hconsts_eq : consts = bks.map fun q ↦ seeds q.1 t := by
          simp [consts, ishape]
        set col : (ℕ × List α) → Bool :=
          fun q ↦ hasCollision (levelTwoHashes hash (seeds q.1 t) q.2)
        have hcol_eq : segCollisions shape (segHashesFlat hash defaultSeed shape consts keys) =
            bks.map col := by
          rw [hshape_eq, hconsts_eq]
          rw [segCollisions_segHashesFlat_eq hash defaultSeed (bks.map Prod.snd)
            (bks.map fun q ↦ seeds q.1 t) (by simp)]
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          simp [col]
        have hres_eq : segResult ishape consts (bks.map col) =
            ((bks.filter col).map fun q ↦ (q.1, q.2.length),
              (bks.filter fun q ↦ !col q).map fun q ↦ (q.1, seeds q.1 t)) := by
          rw [hconsts_eq]
          exact segResult_eq_filter bks (fun q ↦ seeds q.1 t) col
        have hkeys_eq : segKeys shape (bks.map col) keys =
            ((bks.filter col).map Prod.snd).flatten := by
          rw [hshape_eq, segKeys_flatten_eq (bks.map Prod.snd) (bks.map col) (by simp)]
          congr 1
          clear hfl hne_keys hcol_eq hres_eq
          induction bks with
          | nil => simp
          | cons q qs ihq =>
            simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            cases col q <;> simp [ihq]
        set bks' := bks.filter col
        set iconsts' := (bks.filter fun q ↦ !col q).map fun q ↦ (q.1, seeds q.1 t)
        have hnd' : (bks'.map Prod.fst).Nodup := (List.filter_sublist.map Prod.fst).nodup hnd
        have hne' : ∀ q ∈ bks', q.2 ≠ [] := fun q hq ↦ hne q (List.mem_filter.mp hq).1
        have hstep_eq : segMake2AuxFlat hash defaultSeed seeds t (fuel + 1) ishape keys =
            (segMake2AuxFlat hash defaultSeed seeds (t + 1) fuel
              (bks'.map fun q ↦ (q.1, q.2.length)) ((bks'.map Prod.snd).flatten)).map
              (iconsts' ++ ·) := by
          have haux_cons : segMake2AuxFlat hash defaultSeed seeds t (fuel + 1) ishape (k₀ :: ks₀) =
              (segMake2AuxFlat hash defaultSeed seeds (t + 1) fuel
                (segResult ishape consts (segCollisions shape
                  (segHashesFlat hash defaultSeed shape consts (k₀ :: ks₀)))).1
                (segKeys shape (segCollisions shape
                  (segHashesFlat hash defaultSeed shape consts (k₀ :: ks₀))) (k₀ :: ks₀))).map
                ((segResult ishape consts (segCollisions shape
                  (segHashesFlat hash defaultSeed shape consts (k₀ :: ks₀)))).2 ++ ·) := rfl
          rw [hfl, haux_cons, ← hfl, hcol_eq, hres_eq, hkeys_eq]
        obtain ⟨ih_some, ih_isSome⟩ := ih (t + 1) bks' hnd' hne'
        have huniq_bks : ∀ {q₁ q₂ : ℕ × List α}, q₁ ∈ bks → q₂ ∈ bks → q₁.1 = q₂.1 → q₁ = q₂ := by
          intro q₁ q₂ hq₁ hq₂ hfst
          obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hq₁
          obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hq₂
          have hf : (bks.map Prod.fst)[i₁]'(by simpa using hi₁) =
              (bks.map Prod.fst)[i₂]'(by simpa using hi₂) := by simpa using hfst
          have hi12 := (List.Nodup.getElem_inj_iff hnd).mp hf
          subst hi12
          rfl
        constructor
        · intro res hres
          rw [← hfl, hstep_eq] at hres
          cases hrec : segMake2AuxFlat hash defaultSeed seeds (t + 1) fuel
              (bks'.map fun q ↦ (q.1, q.2.length)) ((bks'.map Prod.snd).flatten) with
          | none => simp [hrec] at hres
          | some res' =>
            rw [hrec, Option.map_some, Option.some.injEq] at hres
            subst hres
            obtain ⟨hnd_r', hmem_r', hspec_r'⟩ := ih_some res' hrec
            have hdisj : ∀ j, j ∈ iconsts'.map Prod.fst → j ∉ res'.map Prod.fst := by
              intro j hj1 hj2
              rw [hmem_r'] at hj2
              simp only [iconsts', List.map_map, List.mem_map, Function.comp_apply,
                List.mem_filter] at hj1
              simp only [bks', List.mem_map, List.mem_filter] at hj2
              obtain ⟨q₁, ⟨hq₁, hnc₁⟩, rfl⟩ := hj1
              obtain ⟨q₂, ⟨hq₂, hc₂⟩, hqeq⟩ := hj2
              have hq12 := huniq_bks hq₁ hq₂ hqeq.symm
              subst hq12
              simp [hc₂] at hnc₁
            have hnd_ic : (iconsts'.map Prod.fst).Nodup := by
              have hmap_ic : iconsts'.map Prod.fst =
                  (bks.filter fun q ↦ !col q).map Prod.fst := by
                simp [iconsts', List.map_map, Function.comp_def]
              rw [hmap_ic]
              exact (List.filter_sublist.map Prod.fst).nodup hnd
            refine ⟨?_, ?_, ?_⟩
            · rw [List.map_append, List.nodup_append]
              exact ⟨hnd_ic, hnd_r', fun a ha b hb hab ↦ hdisj a ha (hab ▸ hb)⟩
            · intro j
              rw [List.map_append, List.mem_append, hmem_r']
              constructor
              · rintro (h1 | h2)
                · simp only [iconsts', List.map_map, List.mem_map, Function.comp_apply,
                    List.mem_filter] at h1
                  obtain ⟨q, ⟨hq, _⟩, rfl⟩ := h1
                  exact List.mem_map.mpr ⟨q, hq, rfl⟩
                · simp only [bks', List.mem_map, List.mem_filter] at h2
                  obtain ⟨q, ⟨hq, _⟩, rfl⟩ := h2
                  exact List.mem_map.mpr ⟨q, hq, rfl⟩
              · intro hj
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
                cases hcq : col q with
                | true =>
                  exact Or.inr (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hcq⟩, rfl⟩)
                | false =>
                  refine Or.inl ?_
                  simp only [iconsts', List.map_map, List.mem_map, Function.comp_apply,
                    List.mem_filter]
                  exact ⟨q, ⟨hq, by simp [hcq]⟩, rfl⟩
            · intro q hq cs hmem
              rw [List.mem_append] at hmem
              rcases hmem with h1 | h2
              · simp only [iconsts', List.mem_map, List.mem_filter, Prod.mk.injEq] at h1
                obtain ⟨q', ⟨hq', hnc'⟩, hfst, hcs⟩ := h1
                have hqq' := huniq_bks hq' hq hfst
                subst hqq'
                subst hcs
                have hcol_f : hasCollision (levelTwoHashes hash (seeds q'.1 t) q'.2) = false := by
                  simpa [col] using hnc'
                simp [make2FuelFrom, hcol_f]
              · have hq_in_r' : q.1 ∈ res'.map Prod.fst :=
                  List.mem_map.mpr ⟨(q.1, cs), h2, rfl⟩
                rw [hmem_r'] at hq_in_r'
                simp only [bks', List.mem_map, List.mem_filter] at hq_in_r'
                obtain ⟨q', ⟨hq', hc'⟩, hfst⟩ := hq_in_r'
                have hqq' := huniq_bks hq' hq hfst
                subst hqq'
                have hcol_t : hasCollision (levelTwoHashes hash (seeds q'.1 t) q'.2) = true := hc'
                simp only [make2FuelFrom, hcol_t, ↓reduceIte]
                exact hspec_r' q' (List.mem_filter.mpr ⟨hq', hc'⟩) cs h2
        · intro hall
          rw [← hfl, hstep_eq]
          have hall' : ∀ q ∈ bks', (make2FuelFrom hash (seeds q.1) (t + 1) fuel q.2).isSome := by
            intro q hq
            rcases List.mem_filter.mp hq with ⟨hqb, hcq⟩
            have hq_all := hall q hqb
            simpa [make2FuelFrom, col, hcq] using hq_all
          have hrec_isSome := ih_isSome hall'
          cases hrec : segMake2AuxFlat hash defaultSeed seeds (t + 1) fuel
              (bks'.map fun q ↦ (q.1, q.2.length)) ((bks'.map Prod.snd).flatten) with
          | none => simp [hrec] at hrec_isSome
          | some _ => simp

/-- Helper decomposing `make1Flat`'s non-empty bucket list `bks` for reuse in equivalence and
witness proofs. -/
theorem make1Flat_bks_decomp {Seed α : Type*} (hash : Seed → α → ℕ) (const : Seed)
    {keys : List α} (hne : keys ≠ []) :
    let n := keys.length
    let hs := keys.map (levelOneHash hash n const)
    let bksAll := groupby n hs keys
    let shape := hist n hs (List.replicate n 1)
    let bks := ((List.range n).zip bksAll).filter fun p ↦ !p.2.isEmpty
    dpSort (hs.zip keys) = (bks.map Prod.snd).flatten ∧
    ((List.range shape.length).zip shape).filter (fun p ↦ p.2 != 0) =
      (bks.map fun p ↦ (p.1, p.2.length)) ∧
    (bks.map Prod.fst).Nodup ∧
    (∀ p ∈ bks, p.2 ≠ []) := by
  intro n hs bksAll shape bks
  have hpos : 0 < n := List.length_pos_iff.mpr hne
  have hhs_bound : ∀ h ∈ hs, h < n := fun h hh ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hh
    exact levelOneHash_lt hash hpos const k
  have hskeys_eq : dpSort (hs.zip keys) = bksAll.flatten :=
    dpSort_zip_eq_flatten_groupby n hs keys hhs_bound
  have hshape_eq : shape = bksAll.map List.length :=
    (groupby_map_length_eq_hist n hs keys (by simp [hs])).symm
  have hflat_eq : bksAll.flatten = (bks.map Prod.snd).flatten := by
    have h1 : bks.map Prod.snd = bksAll.filter fun l ↦ !l.isEmpty := by
      have hb : bksAll.length = n := by simp [bksAll]
      simpa [bks, ← hb] using range_zip_filter_snd bksAll (fun l ↦ !l.isEmpty)
    rw [h1]
    clear h1 hskeys_eq hshape_eq
    induction bksAll with
    | nil => simp
    | cons y ys ih => cases y <;> simp [ih]
  have hishape_eq : ((List.range shape.length).zip shape).filter (fun p ↦ p.2 != 0) =
      bks.map fun p ↦ (p.1, p.2.length) := by
    have hlen_sh : shape.length = n := by simp [shape]
    rw [hlen_sh, hshape_eq]
    have h1 : (List.range n).zip (bksAll.map List.length) =
        ((List.range n).zip bksAll).map fun p ↦ (p.1, p.2.length) := by
      apply List.ext_getElem (by simp [bksAll])
      intro i hi₁ hi₂
      simp
    rw [h1, List.filter_map]
    congr 1
    apply List.filter_congr
    intro p _
    rcases p with ⟨idx, bk⟩
    cases bk <;> simp
  have hnd_bks : (bks.map Prod.fst).Nodup := by
    have hsub : (bks.map Prod.fst).Sublist (((List.range n).zip bksAll).map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    have hfst : ((List.range n).zip bksAll).map Prod.fst = List.range n :=
      List.map_fst_zip (by simp [bksAll])
    have hnd_r : (((List.range n).zip bksAll).map Prod.fst).Nodup := by
      rw [hfst]
      exact List.nodup_range
    exact hsub.nodup hnd_r
  have hne_bks : ∀ p ∈ bks, p.2 ≠ [] := by
    intro p hp
    have := (List.mem_filter.mp hp).2
    cases h2 : p.2 with
    | nil => simp [h2] at this
    | cons _ _ => simp
  exact ⟨hskeys_eq.trans hflat_eq, hishape_eq, hnd_bks, hne_bks⟩

/-- **Flattened vs. Functional Equivalence (`main.tex:443-594`)**: under coupled per-bucket round
seeds, whenever `make1Flat` returns `some hcFlat`, `hcFlat` is well-formed and collision-free,
and for every non-empty bucket `j`, `hcFlat.consts[j]` equals the exact collision-free seed found
by functional `make_2` on bucket `j`. -/
theorem make1Flat_eq_make1Functional_on_nonempty {Seed α : Type*} [DecidableEq α]
    (hash : Seed → α → ℕ) (const defaultSeed : Seed) (seeds : ℕ → ℕ → Seed) (fuel : ℕ)
    {keys : List α} (hne : keys ≠ []) {hcFlat : HashConstruction Seed}
    (hflat : make1Flat hash const defaultSeed seeds fuel keys = some hcFlat) :
    IsWellFormed hash keys hcFlat ∧ IsCollisionFree hash keys hcFlat ∧
      hcFlat.const = const ∧ hcFlat.consts.length = keys.length ∧
      ∀ (j : ℕ) (hj : j < keys.length),
        let bk := (groupby keys.length (keys.map (levelOneHash hash keys.length const))
          keys)[j]'(by simpa using hj)
        bk ≠ [] →
          make2FuelFrom hash (seeds j) 0 fuel bk = some (hcFlat.consts.getD j defaultSeed) := by
  set n := keys.length
  set hs := keys.map (levelOneHash hash n const)
  set bksAll := groupby n hs keys
  set shape := hist n hs (List.replicate n 1)
  set bks := ((List.range n).zip bksAll).filter fun p ↦ !p.2.isEmpty
  obtain ⟨hflat_eq, hishape_eq, hnd_bks, hne_bks⟩ := make1Flat_bks_decomp hash const hne
  have hshape_eq : shape = bksAll.map List.length :=
    (groupby_map_length_eq_hist n hs keys (by simp [hs])).symm
  unfold make1Flat segMake2Flat at hflat
  simp only [hflat_eq, hishape_eq, Option.map_eq_some_iff] at hflat
  rcases hflat with ⟨consts, ⟨res, haux, rfl⟩, rfl⟩
  obtain ⟨hspec_some, _⟩ := segMake2AuxFlat_spec hash defaultSeed seeds 0 fuel bks hnd_bks hne_bks
  obtain ⟨hnd_res, hmem_res, hmake2_res⟩ := hspec_some res haux
  have hshape_len : shape.length = keys.length := by simp [shape, n]
  have hlen_consts : (scatter (List.replicate shape.length defaultSeed)
      res.unzip.1 res.unzip.2).length = keys.length := by
    simp [scatter_length, hshape_len]
  have hunzip1 : res.unzip.1 = res.map Prod.fst := by simp
  have hunzip2 : res.unzip.2 = res.map Prod.snd := by simp
  have hnonempty_spec : ∀ (j : ℕ) (hj : j < keys.length),
      let bk := bksAll[j]'(by simpa [bksAll, n] using hj)
      bk ≠ [] →
        make2FuelFrom hash (seeds j) 0 fuel bk =
          some ((scatter (List.replicate shape.length defaultSeed)
            res.unzip.1 res.unzip.2).getD j defaultSeed) := by
    intro j hj bk hbk_ne
    have hjb_mem : (j, bk) ∈ bks := by
      rw [List.mem_filter]
      refine ⟨?_, by cases hbk : bk <;> simp_all⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [bksAll, n, hj], by simp [bk]⟩
    have hj_in_res : j ∈ res.map Prod.fst :=
      (hmem_res j).mpr (List.mem_map.mpr ⟨(j, bk), hjb_mem, rfl⟩)
    obtain ⟨k, hk, hget_k⟩ := List.mem_iff_getElem.mp hj_in_res
    have hk_res : k < res.length := by simpa using hk
    have hfst_k : res[k].1 = j := by simpa using hget_k
    have hpair_mem : (j, res[k].2) ∈ res := by
      rw [← hfst_k]
      exact List.getElem_mem hk_res
    have hmk2 := hmake2_res (j, bk) hjb_mem res[k].2 hpair_mem
    have hnd_u1 : res.unzip.1.Nodup := by rwa [hunzip1]
    have hlen_u12 : res.unzip.1.length = res.unzip.2.length := by simp
    have hk_u1 : k < res.unzip.1.length := by simp [hk_res]
    have hidx_lt : res.unzip.1[k]'hk_u1 < (List.replicate shape.length defaultSeed).length := by
      simp [hfst_k, hshape_len, hj]
    have hsc := scatter_getElem_of_nodup (List.replicate shape.length defaultSeed)
      res.unzip.1 res.unzip.2 hlen_u12 hnd_u1 (k := k) hk_u1 hidx_lt
    have hgetD : (scatter (List.replicate shape.length defaultSeed)
        res.unzip.1 res.unzip.2).getD j defaultSeed = res[k].2 := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlen_consts.symm ▸ hj), Option.getD_some]
      simpa [hunzip1, hunzip2, hfst_k] using hsc
    rw [hgetD]
    exact hmk2
  refine ⟨isWellFormed_of_nonempty hash _, ?_, rfl, hlen_consts, hnonempty_spec⟩
  rw [isCollisionFree_iff_secondary_injOn hash hne]
  intro j hj
  set bk := bksAll[j]'(by simpa [bksAll, n] using hj)
  intro x hx y hy hxy
  have hx_bk : x ∈ bk := by
    rw [mem_groupby_getElem n hs keys (by simp [hs]) hj]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx.1
    exact ⟨i, hi, by simpa [hs] using hx.2, rfl⟩
  have hy_bk : y ∈ bk := by
    rw [mem_groupby_getElem n hs keys (by simp [hs]) hj]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy.1
    exact ⟨i, hi, by simpa [hs] using hy.2, rfl⟩
  have hbk_ne : bk ≠ [] := List.ne_nil_of_mem hx_bk
  have hmk2 := hnonempty_spec j hj hbk_ne
  have hinj := make2FuelFrom_eq_some_injOn hash (seeds j) hmk2
  have hconst_getD : (scatter (List.replicate shape.length defaultSeed)
      res.unzip.1 res.unzip.2).getD j const =
      (scatter (List.replicate shape.length defaultSeed)
        res.unzip.1 res.unzip.2).getD j defaultSeed := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hlen_consts.symm ▸ hj), Option.getD_some, Option.getD_some]
  have hbk_len : bk.length = hs.count j := by
    have hget : (bksAll.map List.length)[j]'(by simp [bksAll, n, hj]) =
        shape[j]'(by simp [hshape_len, hj]) := by simp only [hshape_eq]
    rw [List.getElem_map] at hget
    have hlen_hs : hs.length = keys.length := by simp [hs]
    rw [hget]
    simpa only [shape, n, ← hlen_hs] using hist_rep_one_getElem keys.length hs hj
  have hsh_eq : (levelOneShape hash const keys)[j]'(by simpa using hj) = bk.length ^ 2 := by
    rw [levelOneShape_getElem hash const keys hj, hbk_len]
  change hash ((scatter (List.replicate shape.length defaultSeed)
      res.unzip.1 res.unzip.2).getD j const) x %
      (levelOneShape hash const keys)[j]'(by simpa using hj) =
    hash ((scatter (List.replicate shape.length defaultSeed)
      res.unzip.1 res.unzip.2).getD j const) y %
      (levelOneShape hash const keys)[j]'(by simpa using hj) at hxy
  rw [hconst_getD, hsh_eq] at hxy
  exact hinj hx_bk hy_bk hxy

/-! ### Semantic API lemmas exported for `Sortless.lean` -/

/-- `segHashesFlat` maps `segHashEntry` over `(repiota shape).zip keys`. -/
theorem segHashesFlat_eq_map {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (shape : List ℕ) (consts : List Seed) (keys : List α) :
    segHashesFlat hash defaultSeed shape consts keys =
      ((repiota shape).zip keys).map (segHashEntry hash defaultSeed shape consts) := by
  rfl

/-- Permutation invariance of `segCollisions` (inherits from `hist_count_eq_of_perm`). -/
theorem segCollisions_eq_of_perm (shape : List ℕ) {hs₁ hs₂ : List ℕ} (hperm : hs₁.Perm hs₂) :
    segCollisions shape hs₁ = segCollisions shape hs₂ := by
  unfold segCollisions
  dsimp only
  rw [hist_count_eq_of_perm _ hperm]

/-- Shape lengths remaining after `segResult` match filtering by `collisions`. -/
theorem segResult_fst_map_snd {Seed : Type*} (ishape : List (ℕ × ℕ)) (consts : List Seed)
    (collisions : List Bool) (hlen : collisions.length = ishape.length) :
    (segResult ishape consts collisions).1.map Prod.snd =
      (((ishape.map Prod.snd).zip collisions).filter Prod.snd).map Prod.fst := by
  unfold segResult
  simp only [List.partition_eq_filter_filter]
  rw [filterMap_getElem?_range]
  have haux : ∀ (k : ℕ) (ys : List (ℕ × ℕ)) (cs : List Bool), cs.length = ys.length →
      ((((List.range' k ys.length).zip ys).filter fun q ↦ cs.getD (q.1 - k) false).map
        fun q ↦ q.2.2) =
      (((ys.map Prod.snd).zip cs).filter Prod.snd).map Prod.fst := by
    intro k ys
    induction ys generalizing k with
    | nil =>
      intro cs hcs
      cases cs <;> simp_all
    | cons y ys ih =>
      intro cs hcs
      cases cs with
      | nil => simp at hcs
      | cons c cs =>
        simp only [List.length_cons, Nat.succ.injEq] at hcs
        simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons,
          Nat.sub_self, List.getD_cons_zero, List.map_cons]
        have htail : (((List.range' (k + 1) ys.length).zip ys).filter
            fun q ↦ (c :: cs).getD (q.1 - k) false) =
            (((List.range' (k + 1) ys.length).zip ys).filter
              fun q ↦ cs.getD (q.1 - (k + 1)) false) := by
          apply List.filter_congr
          intro q hq
          have hq1 := (List.of_mem_zip hq).1
          rw [List.mem_range'] at hq1
          have hsub : q.1 - k = (q.1 - (k + 1)) + 1 := by omega
          simp [hsub]
        rw [htail]
        cases c with
        | true =>
          simp only [↓reduceIte, List.map_cons]
          exact congrArg (y.2 :: ·) (ih (k + 1) cs hcs)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (k + 1) cs hcs
  have h1 := haux 0 ishape collisions hlen
  simp only [List.range_eq_range', List.map_map, Function.comp_def]
  simpa only [Nat.sub_zero] using h1

/-- Equation lemma for `segKeys`. -/
theorem segKeys_eq_filter_zip {α : Type*} (shape : List ℕ) (collisions : List Bool)
    (keys : List α) :
    segKeys shape collisions keys =
      ((((repiota shape).map fun i ↦ collisions.getD i false).zip keys).filter Prod.fst).map
        Prod.snd := by
  rfl

/-- Base case of `segMake2AuxFlat` on empty `keys`. -/
@[simp]
theorem segMake2AuxFlat_nil {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (t fuel : ℕ) (ishape : List (ℕ × ℕ)) :
    segMake2AuxFlat hash defaultSeed seeds t fuel ishape [] = some [] := by
  cases fuel <;> rfl

/-- Out-of-fuel case of `segMake2AuxFlat` on non-empty `keys`. -/
@[simp]
theorem segMake2AuxFlat_zero_cons {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (t : ℕ) (ishape : List (ℕ × ℕ)) (k : α) (ks : List α) :
    segMake2AuxFlat hash defaultSeed seeds t 0 ishape (k :: ks) = none := by
  rfl

/-- Step recurrence of `segMake2AuxFlat` on non-empty `keys` with positive fuel. -/
theorem segMake2AuxFlat_succ_cons {Seed α : Type*} (hash : Seed → α → ℕ) (defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (t fuel : ℕ) (ishape : List (ℕ × ℕ)) (k : α) (ks : List α) :
    let shape := ishape.map Prod.snd
    let consts := ishape.map fun p ↦ seeds p.1 t
    let hashes := segHashesFlat hash defaultSeed shape consts (k :: ks)
    let collisions := segCollisions shape hashes
    let resPair := segResult ishape consts collisions
    let keys' := segKeys shape collisions (k :: ks)
    segMake2AuxFlat hash defaultSeed seeds t (fuel + 1) ishape (k :: ks) =
      (segMake2AuxFlat hash defaultSeed seeds (t + 1) fuel resPair.1 keys').map
        (resPair.2 ++ ·) := by
  rfl

/-- Equation lemma for `make1Flat`. -/
theorem make1Flat_eq_map {Seed α : Type*} (hash : Seed → α → ℕ) (const defaultSeed : Seed)
    (seeds : ℕ → ℕ → Seed) (fuel : ℕ) (keys : List α) :
    let n := keys.length
    let hashes := keys.map (levelOneHash hash n const)
    let skeys := dpSort (hashes.zip keys)
    let shape := hist n hashes (List.replicate n 1)
    let ishape := ((List.range n).zip shape).filter fun p ↦ p.2 != 0
    make1Flat hash const defaultSeed seeds fuel keys =
      ((segMake2AuxFlat hash defaultSeed seeds 0 fuel ishape skeys).map fun res ↦
        scatter (List.replicate n defaultSeed) res.unzip.1 res.unzip.2).map
        fun consts ↦ ⟨const, consts⟩ := by
  simp [make1Flat, segMake2Flat]

end Papers.arxiv_2508_11443
