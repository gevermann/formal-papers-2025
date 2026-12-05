module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.InResolution

/-!
# Stretch Gadgets and Stretched Networks (Definition 11)

This module formalizes Definition 11 (`def:str` / `def:strfull`, `main.tex:994-1001, 1390-1429`):
* `GadgetVert`: the indexed fresh vertices `u_{i,j}`, `u'_{i,j}`, `u_{d,j}`, and `w_{i,j,k}`.
* `gadgetVertList`: the exact topological insertion ordering of `main.tex:1556-1564`.
* `stretchSucc` / `stretchPred`: dual successor/predecessor specification of all gadget arcs,
  verified to match the 16 arc families of Definition 11 verbatim.
* `stretchVertexWith`, `StretchStep`, `IsStretchStep`, `IsStretched`, and `stretchNetwork`:
  stretching one high-out-degree vertex or all vertices of out-degree `≥ 3`, preserving
  `IsNetwork`, `leaves`, and in-degrees while reducing `maxOutDeg` to `≤ 2`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

/-! ### Abstract Stretch Gadget (Definition 11) -/

/-- Fresh vertices added when stretching a vertex `v` of out-degree `d ≥ 3` (Definition 11,
`main.tex:1397-1400`):
* `u i j` for `i ∈ [2, d - 1], j ∈ [1, i]` and `i = d, j ∈ [2, d - 1]`
* `u' i j` for `i ∈ [3, d - 1], j ∈ [2, i - 1]`
* `w i j k` for `i, j ∈ [1, d - 1], k ∈ [1, 4]` -/
inductive GadgetVert where
  | u (i j : ℕ)
  | u' (i j : ℕ)
  | w (i j k : ℕ)
  deriving DecidableEq

/-- Predicate characterizing valid gadget vertices for out-degree `d ≥ 3`
(`main.tex:1397-1400`). -/
@[expose] def IsGadgetVert (d : ℕ) : GadgetVert → Prop
  | .u i j => (2 ≤ i ∧ i ≤ d - 1 ∧ 1 ≤ j ∧ j ≤ i) ∨ (i = d ∧ 2 ≤ j ∧ j ≤ d - 1)
  | .u' i j => 3 ≤ i ∧ i ≤ d - 1 ∧ 2 ≤ j ∧ j ≤ i - 1
  | .w i j k => 1 ≤ i ∧ i ≤ d - 1 ∧ 1 ≤ j ∧ j ≤ d - 1 ∧ 1 ≤ k ∧ k ≤ 4

/-- Characterization of `IsGadgetVert d (.u i j)`. -/
theorem isGadgetVert_u (d i j : ℕ) :
    IsGadgetVert d (.u i j) ↔
      (2 ≤ i ∧ i ≤ d - 1 ∧ 1 ≤ j ∧ j ≤ i) ∨ (i = d ∧ 2 ≤ j ∧ j ≤ d - 1) :=
  Iff.rfl

/-- Characterization of `IsGadgetVert d (.u' i j)`. -/
theorem isGadgetVert_u' (d i j : ℕ) :
    IsGadgetVert d (.u' i j) ↔ 3 ≤ i ∧ i ≤ d - 1 ∧ 2 ≤ j ∧ j ≤ i - 1 :=
  Iff.rfl

/-- Characterization of `IsGadgetVert d (.w i j k)`. -/
theorem isGadgetVert_w (d i j k : ℕ) :
    IsGadgetVert d (.w i j k) ↔
      1 ≤ i ∧ i ≤ d - 1 ∧ 1 ≤ j ∧ j ≤ d - 1 ∧ 1 ≤ k ∧ k ≤ 4 :=
  Iff.rfl

instance (d : ℕ) (g : GadgetVert) : Decidable (IsGadgetVert d g) := by
  cases g <;> unfold IsGadgetVert <;> infer_instance

/-- The exact insertion list of gadget vertices from the proof of Lemma 9 (`main.tex:1556-1564`):
1. For `i = 2 .. d - 1`: `u i 1 .. u i i`, then `u' i 2 .. u' i (i - 1)`.
2. For `j = 2 .. d - 1`: `u d j`.
3. For `i = 1 .. d - 1`, `j = 1 .. d - 1`, `k = 1 .. 4`: `w i j k`. -/
@[expose] def gadgetVertList (d : ℕ) : List GadgetVert :=
  ((List.range (d - 2)).flatMap fun idx =>
      let i := idx + 2
      ((List.range i).map fun j0 => GadgetVert.u i (j0 + 1)) ++
      ((List.range (i - 2)).map fun j0 => GadgetVert.u' i (j0 + 2))) ++
  ((List.range (d - 2)).map fun j0 => GadgetVert.u d (j0 + 2)) ++
  ((List.range (d - 1)).flatMap fun i0 =>
    (List.range (d - 1)).flatMap fun j0 =>
      (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1))

/-- Explicit expansion of `gadgetVertList d`. -/
theorem gadgetVertList_eq (d : ℕ) :
    gadgetVertList d =
      ((List.range (d - 2)).flatMap fun idx =>
          let i := idx + 2
          ((List.range i).map fun j0 => GadgetVert.u i (j0 + 1)) ++
          ((List.range (i - 2)).map fun j0 => GadgetVert.u' i (j0 + 2))) ++
      ((List.range (d - 2)).map fun j0 => GadgetVert.u d (j0 + 2)) ++
      ((List.range (d - 1)).flatMap fun i0 =>
        (List.range (d - 1)).flatMap fun j0 =>
          (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1)) :=
  rfl

/-- Membership in `gadgetVertList d` equals `IsGadgetVert d`. -/
theorem mem_gadgetVertList_iff {d : ℕ} (hd : 3 ≤ d) {g : GadgetVert} :
    g ∈ gadgetVertList d ↔ IsGadgetVert d g := by
  unfold gadgetVertList IsGadgetVert
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  cases g with
  | u i j =>
    constructor
    · rintro ((⟨idx, hidx, ⟨j0, hj0, hEq⟩ | ⟨j0, _, hEq⟩⟩ | ⟨j0, hj0, hEq⟩) |
        ⟨_, _, _, _, _, _, hEq⟩)
      · cases hEq; left; omega
      · cases hEq
      · cases hEq; right; omega
      · cases hEq
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨rfl, h1, h2⟩)
      · left; left; exact ⟨i - 2, by omega, Or.inl ⟨j - 1, by omega, by congr 1 <;> omega⟩⟩
      · left; right; exact ⟨j - 2, by omega, by congr 1; omega⟩
  | u' i j =>
    constructor
    · rintro ((⟨idx, hidx, ⟨_, _, hEq⟩ | ⟨j0, hj0, hEq⟩⟩ | ⟨_, _, hEq⟩) |
        ⟨_, _, _, _, _, _, hEq⟩)
      · cases hEq
      · cases hEq; omega
      · cases hEq
      · cases hEq
    · rintro ⟨h1, h2, h3, h4⟩
      left; left; exact ⟨i - 2, by omega, Or.inr ⟨j - 2, by omega, by congr 1 <;> omega⟩⟩
  | w i j k =>
    constructor
    · rintro ((⟨_, _, ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩⟩ | ⟨_, _, hEq⟩) |
        ⟨i0, hi0, j0, hj0, k0, hk0, hEq⟩)
      · cases hEq
      · cases hEq
      · cases hEq
      · cases hEq; omega
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      right; exact ⟨i - 1, by omega, j - 1, by omega, k - 1, by omega, by congr 1 <;> omega⟩

/-- `gadgetVertList d` has no duplicate entries. -/
theorem gadgetVertList_nodup {d : ℕ} : (gadgetVertList d).Nodup := by
  unfold gadgetVertList
  refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun idx _ => List.Nodup.append
        (List.nodup_range.map fun a b h => by cases h; omega)
        (List.nodup_range.map fun a b h => by cases h; omega) ?_,
      List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    · intro g h1 h2
      simp only [List.mem_map, List.mem_range] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; cases hEq
    · intro g h1 h2
      simp only [List.mem_append, List.mem_map, List.mem_range] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases h2 with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
      · cases hEq; exact hab (by omega)
      · cases hEq
      · cases hEq
      · cases hEq; exact hab (by omega)
  · exact List.nodup_range.map fun a b h => by cases h; omega
  · intro g h1 h2
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at h1 h2
    rcases h1 with ⟨idx, hidx, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> rcases h2 with ⟨_, _, hEq⟩
    · cases hEq; omega
    · cases hEq
  · rw [List.nodup_flatMap]
    refine ⟨fun i0 _ => ?_, List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab g h1 h2 => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j0 _ => List.nodup_range.map fun a b h => by cases h; omega,
        List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab g h1 h2 => ?_⟩
      simp only [List.mem_map, List.mem_range] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; cases hEq; exact hab (by omega)
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, hEq⟩
      cases hEq; exact hab (by omega)
  · intro g h1 h2
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h1 h2
    rcases h2 with ⟨_, _, _, _, _, _, rfl⟩
    rcases h1 with ⟨_, _, ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩⟩ | ⟨_, _, hEq⟩ <;> cases hEq

/-- Topological rank of every gadget vertex in the exact order of `gadgetVertList d`. -/
@[expose] def gadgetRank (d : ℕ) : GadgetVert → ℕ
  | .u i j => i * (2 * d) + j
  | .u' i j => i * (2 * d) + d + j
  | .w i j k => (d + 1) * (2 * d) + (i * d + j) * 5 + k

/-- Topological rank of `GadgetVert.u i j`. -/
theorem gadgetRank_u (d i j : ℕ) : gadgetRank d (.u i j) = i * (2 * d) + j :=
  rfl

/-- Topological rank of `GadgetVert.u' i j`. -/
theorem gadgetRank_u' (d i j : ℕ) : gadgetRank d (.u' i j) = i * (2 * d) + d + j :=
  rfl

/-- Topological rank of `GadgetVert.w i j k`. -/
theorem gadgetRank_w (d i j k : ℕ) :
    gadgetRank d (.w i j k) = (d + 1) * (2 * d) + (i * d + j) * 5 + k :=
  rfl

/-- Exact list of outgoing neighbors of each vertex in `{v} ∪ G_v` (1 or 2 targets, verbatim
Definition 11, `main.tex:1408-1423`). `inl ()` denotes `v`; `inr g` denotes gadget vertex `g`;
output `inl g'` denotes gadget vertex `g'`; output `inr m` denotes child `c_{m+1}` (`m : Fin d`). -/
@[expose] def stretchSucc (d : ℕ) (hd : 3 ≤ d) : Unit ⊕ GadgetVert → List (GadgetVert ⊕ Fin d)
  | .inl () => [.inl (.u 2 1), .inl (.u 2 2)]
  | .inr (.u i j) =>
    if i < d - 1 then
      if j = 1 then [.inl (.u (i + 1) 1), .inl (.u (i + 1) 2)]
      else if j = i then [.inl (.u (i + 1) i), .inl (.u (i + 1) (i + 1))]
      else [.inl (.u' i j)]
    else if i = d - 1 then
      if j = 1 then [.inl (.w 1 1 1), .inl (.u d 2)]
      else if j = d - 1 then [.inl (.u d (d - 1)), .inl (.w 1 (d - 1) 2)]
      else [.inl (.u' i j)]
    else if i = d then [.inl (.w 1 (j - 1) 2)]
    else []
  | .inr (.u' i j) => [.inl (.u (i + 1) j), .inl (.u (i + 1) (j + 1))]
  | .inr (.w i j k) =>
    if k = 1 ∨ k = 2 then [.inl (.w i j 3), .inl (.w i j 4)]
    else if k = 3 then
      if i < d - 1 then
        if j = 1 then [.inl (.w (i + 1) 1 1)]
        else [.inl (.w (i + 1) (j - 1) 2)]
      else if hj : j - 1 < d then [.inr ⟨j - 1, hj⟩]
      else []
    else if k = 4 then
      if j < d - 1 then [.inl (.w i (j + 1) 1)]
      else if i < d - 1 then [.inl (.w (i + 1) (d - 1) 2)]
      else [.inr ⟨d - 1, by omega⟩]
    else []

/-- Outgoing targets of the root `v` (`inl u`) in the stretch gadget. -/
theorem stretchSucc_root (d : ℕ) (hd : 3 ≤ d) (u : Unit) :
    stretchSucc d hd (.inl u) = [.inl (.u 2 1), .inl (.u 2 2)] :=
  rfl

/-- Outgoing targets of `u_{i,j}` in the stretch gadget. -/
theorem stretchSucc_u (d : ℕ) (hd : 3 ≤ d) (i j : ℕ) :
    stretchSucc d hd (.inr (.u i j)) =
      if i < d - 1 then
        if j = 1 then [.inl (.u (i + 1) 1), .inl (.u (i + 1) 2)]
        else if j = i then [.inl (.u (i + 1) i), .inl (.u (i + 1) (i + 1))]
        else [.inl (.u' i j)]
      else if i = d - 1 then
        if j = 1 then [.inl (.w 1 1 1), .inl (.u d 2)]
        else if j = d - 1 then [.inl (.u d (d - 1)), .inl (.w 1 (d - 1) 2)]
        else [.inl (.u' i j)]
      else if i = d then [.inl (.w 1 (j - 1) 2)]
      else [] :=
  rfl

/-- Outgoing targets of `u'_{i,j}` in the stretch gadget. -/
theorem stretchSucc_u' (d : ℕ) (hd : 3 ≤ d) (i j : ℕ) :
    stretchSucc d hd (.inr (.u' i j)) = [.inl (.u (i + 1) j), .inl (.u (i + 1) (j + 1))] :=
  rfl

/-- Outgoing targets of `w_{i,j,k}` in the stretch gadget. -/
theorem stretchSucc_w (d : ℕ) (hd : 3 ≤ d) (i j k : ℕ) :
    stretchSucc d hd (.inr (.w i j k)) =
      if k = 1 ∨ k = 2 then [.inl (.w i j 3), .inl (.w i j 4)]
      else if k = 3 then
        if i < d - 1 then
          if j = 1 then [.inl (.w (i + 1) 1 1)]
          else [.inl (.w (i + 1) (j - 1) 2)]
        else if hj : j - 1 < d then [.inr ⟨j - 1, hj⟩]
        else []
      else if k = 4 then
        if j < d - 1 then [.inl (.w i (j + 1) 1)]
        else if i < d - 1 then [.inl (.w (i + 1) (d - 1) 2)]
        else [.inr ⟨d - 1, by omega⟩]
      else [] :=
  rfl

/-- Exact list of incoming neighbors of each vertex in `G_v ∪ {c_1, ..., c_d}` (1 or 2 sources),
dual to `stretchSucc`. -/
@[expose] def stretchPred (d : ℕ) : GadgetVert ⊕ Fin d → List (Unit ⊕ GadgetVert)
  | .inl (.u i j) =>
    if i = 2 then [.inl ()]
    else if j = 1 then [.inr (.u (i - 1) 1)]
    else if j = i then [.inr (.u (i - 1) (i - 1))]
    else
      let p1 := if j = 2 then GadgetVert.u (i - 1) 1 else GadgetVert.u' (i - 1) (j - 1)
      let p2 := if j = i - 1 then GadgetVert.u (i - 1) (i - 1) else GadgetVert.u' (i - 1) j
      [.inr p1, .inr p2]
  | .inl (.u' i j) => [.inr (.u i j)]
  | .inl (.w i j k) =>
    if k = 1 then
      if j = 1 then
        if i = 1 then [.inr (.u (d - 1) 1)] else [.inr (.w (i - 1) 1 3)]
      else [.inr (.w i (j - 1) 4)]
    else if k = 2 then
      if i = 1 then
        if j < d - 1 then [.inr (.u d (j + 1))] else [.inr (.u (d - 1) (d - 1))]
      else
        if j < d - 1 then [.inr (.w (i - 1) (j + 1) 3)] else [.inr (.w (i - 1) (d - 1) 4)]
    else if k = 3 ∨ k = 4 then [.inr (.w i j 1), .inr (.w i j 2)]
    else []
  | .inr m =>
    if m.1 < d - 1 then [.inr (.w (d - 1) (m.1 + 1) 3)]
    else [.inr (.w (d - 1) (d - 1) 4)]

/-- Incoming sources of `u_{i,j}` in the stretch gadget. -/
theorem stretchPred_u (d i j : ℕ) :
    stretchPred d (.inl (.u i j)) =
      if i = 2 then [.inl ()]
      else if j = 1 then [.inr (.u (i - 1) 1)]
      else if j = i then [.inr (.u (i - 1) (i - 1))]
      else
        let p1 := if j = 2 then GadgetVert.u (i - 1) 1 else GadgetVert.u' (i - 1) (j - 1)
        let p2 := if j = i - 1 then GadgetVert.u (i - 1) (i - 1) else GadgetVert.u' (i - 1) j
        [.inr p1, .inr p2] :=
  rfl

/-- Incoming sources of `u'_{i,j}` in the stretch gadget. -/
theorem stretchPred_u' (d i j : ℕ) :
    stretchPred d (.inl (.u' i j)) = [.inr (.u i j)] :=
  rfl

/-- Incoming sources of `w_{i,j,k}` in the stretch gadget. -/
theorem stretchPred_w (d i j k : ℕ) :
    stretchPred d (.inl (.w i j k)) =
      if k = 1 then
        if j = 1 then
          if i = 1 then [.inr (.u (d - 1) 1)] else [.inr (.w (i - 1) 1 3)]
        else [.inr (.w i (j - 1) 4)]
      else if k = 2 then
        if i = 1 then
          if j < d - 1 then [.inr (.u d (j + 1))] else [.inr (.u (d - 1) (d - 1))]
        else
          if j < d - 1 then [.inr (.w (i - 1) (j + 1) 3)] else [.inr (.w (i - 1) (d - 1) 4)]
      else if k = 3 ∨ k = 4 then [.inr (.w i j 1), .inr (.w i j 2)]
      else [] :=
  rfl

/-- Incoming sources of child target `m : Fin d` in the stretch gadget. -/
theorem stretchPred_child {d : ℕ} (m : Fin d) :
    stretchPred d (.inr m) =
      if m.1 < d - 1 then [.inr (.w (d - 1) (m.1 + 1) 3)]
      else [.inr (.w (d - 1) (d - 1) 4)] :=
  rfl

/-- Validity of a source node in `{v} ∪ G_v`. -/
@[expose] def IsValidSrc (d : ℕ) : Unit ⊕ GadgetVert → Prop
  | .inl () => True
  | .inr g => IsGadgetVert d g

/-- The root source `inl u` is always valid. -/
theorem isValidSrc_inl (d : ℕ) (u : Unit) : IsValidSrc d (.inl u) ↔ True :=
  Iff.rfl

/-- A gadget source `inr g` is valid iff `IsGadgetVert d g`. -/
theorem isValidSrc_inr (d : ℕ) (g : GadgetVert) : IsValidSrc d (.inr g) ↔ IsGadgetVert d g :=
  Iff.rfl

/-- Validity of a target node in `G_v ∪ {c_1, ..., c_d}`. -/
@[expose] def IsValidTgt (d : ℕ) : GadgetVert ⊕ Fin d → Prop
  | .inl g => IsGadgetVert d g
  | .inr _ => True

/-- Every target emitted by `stretchSucc` from a valid source is valid. -/
theorem stretchSucc_valid {d : ℕ} (hd : 3 ≤ d) {x : Unit ⊕ GadgetVert} (hx : IsValidSrc d x)
    {y : GadgetVert ⊕ Fin d} (hy : y ∈ stretchSucc d hd x) : IsValidTgt d y := by
  rcases x with ⟨⟩ | g
  · simp only [stretchSucc, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> (simp only [IsValidTgt, IsGadgetVert]; omega)
  · cases g with
    | u i j =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc] at hy
      rcases hx with hx | hx <;>
        (split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
          rcases hy with rfl | rfl <;>
          (simp only [IsValidTgt, IsGadgetVert, true_and]; omega))
    | u' i j =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;>
        (simp only [IsValidTgt, IsGadgetVert]; omega)
    | w i j k =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc] at hy
      split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl <;> simp only [IsValidTgt, IsGadgetVert]
      all_goals omega

/-- Every source emitted by `stretchPred` from a valid target is valid. -/
theorem stretchPred_valid {d : ℕ} (hd : 3 ≤ d) {y : GadgetVert ⊕ Fin d} (hy : IsValidTgt d y)
    {x : Unit ⊕ GadgetVert} (hx : x ∈ stretchPred d y) : IsValidSrc d x := by
  rcases y with g | m
  · cases g with
    | u i j =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred] at hx
      rcases hy with hy | hy <;>
        (split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          rcases hx with rfl | rfl <;> simp only [IsValidSrc, IsGadgetVert])
      all_goals omega
    | u' i j =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred, List.mem_cons, List.not_mem_nil, or_false] at hx
      cases hx; simp only [IsValidSrc, IsGadgetVert]; omega
    | w i j k =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred] at hx
      split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        rcases hx with rfl | rfl <;>
        (simp only [IsValidSrc, IsGadgetVert, true_and]; omega)
  · simp only [stretchPred] at hx
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      (cases hx; simp only [IsValidSrc, IsGadgetVert]; omega)

private theorem mem_stretchPred_of_mem_stretchSucc {d : ℕ} (hd : 3 ≤ d)
    {x : Unit ⊕ GadgetVert} (hx : IsValidSrc d x)
    {y : GadgetVert ⊕ Fin d} (h : y ∈ stretchSucc d hd x) : x ∈ stretchPred d y := by
  rcases x with ⟨⟩ | g
  · simp only [stretchSucc, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [stretchPred]
  · cases g with
    | u i j =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc] at h
      rcases hx with hx | hx <;>
        (split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
          rcases h with rfl | rfl <;>
          (dsimp only [stretchPred]; (try split_ifs) <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, reduceCtorEq,
              false_or, GadgetVert.u.injEq] <;> omega))
    | u' i j =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        (dsimp only [stretchPred]; split_ifs <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, reduceCtorEq,
            false_or, GadgetVert.u'.injEq, and_true] <;> omega)
    | w i j k =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc] at h
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        (split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
          rcases h with rfl | rfl <;>
          (dsimp only [stretchPred]; split_ifs <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, reduceCtorEq,
              GadgetVert.w.injEq, true_and, and_true, true_or, or_true] <;> omega))

private theorem mem_stretchSucc_of_mem_stretchPred {d : ℕ} (hd : 3 ≤ d)
    {x : Unit ⊕ GadgetVert} {y : GadgetVert ⊕ Fin d} (hy : IsValidTgt d y)
    (h : x ∈ stretchPred d y) : y ∈ stretchSucc d hd x := by
  rcases y with g | m
  · cases g with
    | u i j =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred] at h
      rcases hy with hy | hy <;>
        (split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
          rcases h with rfl | rfl <;>
          (dsimp only [stretchSucc]; (try split_ifs) <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq,
              false_or, GadgetVert.u.injEq, and_true] <;> omega))
    | u' i j =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred, List.mem_cons, List.not_mem_nil, or_false] at h
      cases h
      dsimp only [stretchSucc]; split_ifs <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq] <;>
        omega
    | w i j k =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred] at h
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        (split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
          rcases h with rfl | rfl <;>
          (dsimp only [stretchSucc]; split_ifs <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq,
              false_or, GadgetVert.w.injEq, true_and, and_true, true_or, or_true] <;> omega))
  · simp only [stretchPred] at h
    split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      (cases h; dsimp only [stretchSucc]; split_ifs <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Fin.ext_iff] <;>
        omega)

/-- Exact duality between `stretchSucc` and `stretchPred` on valid nodes. -/
theorem mem_stretchSucc_iff_mem_stretchPred {d : ℕ} (hd : 3 ≤ d)
    {x : Unit ⊕ GadgetVert} (hx : IsValidSrc d x)
    {y : GadgetVert ⊕ Fin d} (hy : IsValidTgt d y) :
    y ∈ stretchSucc d hd x ↔ x ∈ stretchPred d y :=
  ⟨mem_stretchPred_of_mem_stretchSucc hd hx, mem_stretchSucc_of_mem_stretchPred hd hy⟩

/-- `stretchSucc` always produces a duplicate-free list. -/
theorem stretchSucc_nodup {d : ℕ} (hd : 3 ≤ d) {x : Unit ⊕ GadgetVert} (hx : IsValidSrc d x) :
    (stretchSucc d hd x).Nodup := by
  rcases x with ⟨⟩ | g
  · simp [stretchSucc]
  · cases g with
    | u i j =>
      simp only [IsValidSrc, IsGadgetVert] at hx
      simp only [stretchSucc]
      split_ifs <;> simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, Sum.inl.injEq, reduceCtorEq, GadgetVert.u.injEq, not_and,
        not_false_eq_true] <;> (intro _; omega)
    | u' i j =>
      simp [stretchSucc]
    | w i j k =>
      simp only [stretchSucc]
      split_ifs <;> simp

/-- `stretchPred` always produces a duplicate-free list on valid targets. -/
theorem stretchPred_nodup {d : ℕ} (_hd : 3 ≤ d) {y : GadgetVert ⊕ Fin d} (hy : IsValidTgt d y) :
    (stretchPred d y).Nodup := by
  rcases y with g | m
  · cases g with
    | u i j =>
      simp only [IsValidTgt, IsGadgetVert] at hy
      simp only [stretchPred]
      split_ifs <;> simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, Sum.inr.injEq, reduceCtorEq, GadgetVert.u.injEq,
        GadgetVert.u'.injEq, not_and, not_false_eq_true] <;> (intro _; omega)
    | u' i j => simp [stretchPred]
    | w i j k =>
      simp only [stretchPred]
      split_ifs <;> simp
  · simp only [stretchPred]; split_ifs <;> simp

/-- Every valid gadget vertex has `(pred.length, succ.length) ∈ {(1, 2), (2, 1)}`. -/
theorem gadget_deg_trichotomy {d : ℕ} (hd : 3 ≤ d) {g : GadgetVert} (hg : IsGadgetVert d g) :
    ((stretchPred d (.inl g)).length = 1 ∧ (stretchSucc d hd (.inr g)).length = 2) ∨
    ((stretchPred d (.inl g)).length = 2 ∧ (stretchSucc d hd (.inr g)).length = 1) := by
  cases g with
  | u i j =>
    simp only [IsGadgetVert] at hg
    simp only [stretchPred, stretchSucc]
    split_ifs <;> simp <;> omega
  | u' i j =>
    simp only [stretchPred, stretchSucc]; left; simp
  | w i j k =>
    simp only [IsGadgetVert] at hg
    simp only [stretchPred, stretchSucc]
    split_ifs <;> simp <;> omega

/-- Every child `c_m` has exactly 1 predecessor inside the gadget. -/
theorem child_pred_length {d : ℕ} (m : Fin d) :
    (stretchPred d (.inr m)).length = 1 := by
  simp only [stretchPred]; split_ifs <;> rfl

/-- Every internal gadget arc strictly increases `gadgetRank d`. -/
theorem gadgetRank_lt_of_arc {d : ℕ} (hd : 3 ≤ d) {g₁ g₂ : GadgetVert}
    (hg₁ : IsGadgetVert d g₁) (h : Sum.inl g₂ ∈ stretchSucc d hd (.inr g₁)) :
    gadgetRank d g₁ < gadgetRank d g₂ := by
  cases g₁ with
  | u i j =>
    simp only [IsGadgetVert] at hg₁
    simp only [stretchSucc] at h
    rcases hg₁ with hg₁ | ⟨hi, hg₁⟩
    · have h1 : (i + 1) * (2 * d) = i * (2 * d) + 2 * d := Nat.add_one_mul i (2 * d)
      have h2 : (i + 1) * (2 * d) ≤ d * (2 * d) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (d + 1) * (2 * d) = d * (2 * d) + 2 * d := Nat.add_one_mul d (2 * d)
      split_ifs at h <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h <;>
        rcases h with rfl | rfl <;> (simp only [gadgetRank]; omega)
    · subst i
      have h3 : (d + 1) * (2 * d) = d * (2 * d) + 2 * d := Nat.add_one_mul d (2 * d)
      split_ifs at h <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h <;>
        rcases h with rfl | rfl <;> (simp only [gadgetRank]; omega)
  | u' i j =>
    simp only [IsGadgetVert] at hg₁
    simp only [stretchSucc, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h
    rcases h with rfl | rfl <;>
      (simp only [gadgetRank];
        have h1 : (i + 1) * (2 * d) = i * (2 * d) + 2 * d := Nat.add_one_mul i (2 * d);
        omega)
  | w i j k =>
    simp only [IsGadgetVert] at hg₁
    simp only [stretchSucc] at h
    split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at h <;>
      rcases h with rfl | rfl <;>
      (simp only [gadgetRank];
        have h1 : (i + 1) * d = i * d + d := Nat.add_one_mul i d;
        omega)

/-- `gadgetVertList d` is strictly increasing in `gadgetRank d`. -/
theorem gadgetVertList_pairwise_rank_lt {d : ℕ} (hd : 3 ≤ d) :
    (gadgetVertList d).Pairwise fun a b => gadgetRank d a < gadgetRank d b := by
  unfold gadgetVertList
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun idx hidx => ?_, ?_⟩
    · rw [List.mem_range] at hidx
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun {a b} hab => by
          simp only [gadgetRank]; omega
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun {a b} hab => by
          simp only [gadgetRank]; omega
      · intro a ha b hb
        simp only [List.mem_map, List.mem_range] at ha hb
        rcases ha with ⟨j1, hj1, rfl⟩; rcases hb with ⟨j2, hj2, rfl⟩
        simp only [gadgetRank]; omega
    · refine List.pairwise_lt_range.imp_of_mem fun {i1 i2} hi1 hi2 hlt a ha b hb => ?_
      rw [List.mem_range] at hi1 hi2
      simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
      have hmul : (i1 + 2 + 1) * (2 * d) ≤ (i2 + 2) * (2 * d) :=
        Nat.mul_le_mul_right _ (by omega)
      have hstep : (i1 + 2 + 1) * (2 * d) = (i1 + 2) * (2 * d) + 2 * d :=
        Nat.add_one_mul (i1 + 2) (2 * d)
      rcases ha with ⟨j1, hj1, rfl⟩ | ⟨j1, hj1, rfl⟩ <;>
        rcases hb with ⟨j2, hj2, rfl⟩ | ⟨j2, hj2, rfl⟩ <;>
        (simp only [gadgetRank]; omega)
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} hab => by
      simp only [gadgetRank]; omega
  · intro a ha b hb
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨j2, hj2, rfl⟩
    rcases ha with ⟨i1, hi1, ⟨j1, hj1, rfl⟩ | ⟨j1, hj1, rfl⟩⟩ <;>
      (simp only [gadgetRank];
        have hmul : (i1 + 2 + 1) * (2 * d) ≤ d * (2 * d) := Nat.mul_le_mul_right _ (by omega);
        have hstep : (i1 + 2 + 1) * (2 * d) = (i1 + 2) * (2 * d) + 2 * d :=
          Nat.add_one_mul (i1 + 2) (2 * d);
        omega)
  · rw [List.pairwise_flatMap]
    refine ⟨fun i0 hi0 => ?_, ?_⟩
    · rw [List.mem_range] at hi0
      rw [List.pairwise_flatMap]
      refine ⟨fun j0 hj0 => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun {a b} hab => by
          simp only [gadgetRank]; omega
      · refine List.pairwise_lt_range.imp_of_mem fun {j1 j2} hj1 hj2 hlt a ha b hb => ?_
        simp only [List.mem_map, List.mem_range] at ha hb
        rcases ha with ⟨k1, hk1, rfl⟩; rcases hb with ⟨k2, hk2, rfl⟩
        simp only [gadgetRank]; omega
    · refine List.pairwise_lt_range.imp_of_mem fun {i1 i2} hi1 hi2 hlt a ha b hb => ?_
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
      rcases ha with ⟨j1, hj1, k1, hk1, rfl⟩; rcases hb with ⟨j2, hj2, k2, hk2, rfl⟩
      simp only [gadgetRank]
      have hmul : (i1 + 1 + 1) * d ≤ (i2 + 1) * d := Nat.mul_le_mul_right _ (by omega)
      have hstep : (i1 + 1 + 1) * d = (i1 + 1) * d + d := Nat.add_one_mul (i1 + 1) d
      omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at ha hb
    rcases hb with ⟨i2, hi2, j2, hj2, k2, hk2, rfl⟩
    have hstep_d : (d + 1) * (2 * d) = d * (2 * d) + 2 * d := Nat.add_one_mul d (2 * d)
    rcases ha with ⟨i1, hi1, ⟨j1, hj1, rfl⟩ | ⟨j1, hj1, rfl⟩⟩ | ⟨j1, hj1, rfl⟩
    · simp only [gadgetRank]
      have hmul : (i1 + 2) * (2 * d) ≤ d * (2 * d) := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [gadgetRank]
      have hmul : (i1 + 2) * (2 * d) ≤ d * (2 * d) := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [gadgetRank]; omega

/-! ### Stretching a Single Vertex and Stretching a Whole Network -/

section NetworkStretch

variable {V : Type*} [DecidableEq V]

/-- Map a gadget source node `Unit ⊕ GadgetVert` into `V` using `v` and `alloc`. -/
@[expose] def mapSrc (v : V) (alloc : GadgetVert → V) : Unit ⊕ GadgetVert → V
  | .inl () => v
  | .inr g => alloc g

omit [DecidableEq V] in
/-- `mapSrc` maps the root `inl u` to `v`. -/
theorem mapSrc_inl (v : V) (alloc : GadgetVert → V) (u : Unit) :
    mapSrc v alloc (.inl u) = v :=
  rfl

omit [DecidableEq V] in
/-- `mapSrc` maps a gadget vertex `inr g` to `alloc g`. -/
theorem mapSrc_inr (v : V) (alloc : GadgetVert → V) (g : GadgetVert) :
    mapSrc v alloc (.inr g) = alloc g :=
  rfl

/-- Map a gadget target node `GadgetVert ⊕ Fin d` into `V` using `alloc` and child array `child`. -/
@[expose] def mapTgt {d : ℕ} (alloc : GadgetVert → V) (child : Fin d → V) : GadgetVert ⊕ Fin d → V
  | .inl g => alloc g
  | .inr m => child m

omit [DecidableEq V] in
/-- `mapTgt` maps a gadget vertex `inl g` to `alloc g`. -/
theorem mapTgt_inl {d : ℕ} (alloc : GadgetVert → V) (child : Fin d → V) (g : GadgetVert) :
    mapTgt alloc child (.inl g) = alloc g :=
  rfl

omit [DecidableEq V] in
/-- `mapTgt` maps a child index `inr m` to `child m`. -/
theorem mapTgt_inr {d : ℕ} (alloc : GadgetVert → V) (child : Fin d → V) (m : Fin d) :
    mapTgt alloc child (.inr m) = child m :=
  rfl

/-- All gadget arcs emitted by stretching `v` with children `child : Fin d → V` and allocator
`alloc : GadgetVert → V`. -/
def stretchGadgetArcs (v : V) {d : ℕ} (hd : 3 ≤ d) (child : Fin d → V)
    (alloc : GadgetVert → V) : Finset (V × V) :=
  let srcs : List (Unit ⊕ GadgetVert) := .inl () :: (gadgetVertList d).map .inr
  (srcs.flatMap fun x =>
    (stretchSucc d hd x).map fun y => (mapSrc v alloc x, mapTgt alloc child y)).toFinset

/-- Constructive single-vertex stretching (Definition 11, `def:strfull`): stretches vertex `v` of
`N` with `d = N.outDeg v ≥ 3`, child bijection `child : Fin d → V`, and fresh injective allocator
`alloc : GadgetVert → V`. -/
def stretchVertexWith (N : FinDigraph V) (v : V) {d : ℕ} (hd : 3 ≤ d)
    (hv : v ∈ N.verts) (child : Fin d → V)
    (hchild_mem : ∀ m : Fin d, (v, child m) ∈ N.arcs)
    (alloc : GadgetVert → V)
    (halloc_fresh : ∀ g, IsGadgetVert d g → alloc g ∉ N.verts)
    (halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂) :
    FinDigraph V where
  verts := N.verts ∪ ((gadgetVertList d).map alloc).toFinset
  arcs := (N.arcs \ N.outArcs v) ∪ stretchGadgetArcs v hd child alloc
  fst_mem_verts {a b} hab := by
    rcases Finset.mem_union.mp hab with h1 | h2
    · exact Finset.mem_union_left _ (N.fst_mem_verts (Finset.mem_sdiff.mp h1).1)
    · unfold stretchGadgetArcs at h2
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at h2
      rcases h2 with ⟨x, rfl | ⟨g, hg, rfl⟩, _, _, hEq⟩
      · cases hEq; exact Finset.mem_union_left _ hv
      · cases hEq
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩))
  snd_mem_verts {a b} hab := by
    rcases Finset.mem_union.mp hab with h1 | h2
    · exact Finset.mem_union_left _ (N.snd_mem_verts (Finset.mem_sdiff.mp h1).1)
    · unfold stretchGadgetArcs at h2
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at h2
      rcases h2 with ⟨x, hx, y, hy, hEq⟩
      have hx_val : IsValidSrc d x := by
        rcases hx with rfl | ⟨g, hg, rfl⟩
        · trivial
        · exact (mem_gadgetVertList_iff hd).mp hg
      have hy_val := stretchSucc_valid hd hx_val hy
      cases hEq
      rcases y with g' | m
      · exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨g', (mem_gadgetVertList_iff hd).mpr hy_val, rfl⟩))
      · exact Finset.mem_union_left _ (N.snd_mem_verts (hchild_mem m))
  loopless {a b} hab := by
    rcases Finset.mem_union.mp hab with h1 | h2
    · exact N.loopless (Finset.mem_sdiff.mp h1).1
    · unfold stretchGadgetArcs at h2
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at h2
      rcases h2 with ⟨x, hx, y, hy, hEq⟩
      have hx_val : IsValidSrc d x := by
        rcases hx with rfl | ⟨g, hg, rfl⟩
        · trivial
        · exact (mem_gadgetVertList_iff hd).mp hg
      have hy_val := stretchSucc_valid hd hx_val hy
      cases hEq
      rcases x with ⟨⟩ | g₁ <;> rcases y with g₂ | m
      · exact fun h => halloc_fresh g₂ hy_val (by dsimp [mapSrc, mapTgt] at h; exact h ▸ hv)
      · exact fun h => N.loopless (hchild_mem m) h
      · intro h
        dsimp [mapSrc, mapTgt] at h
        have hEqg := halloc_inj g₁ g₂ hx_val hy_val h
        subst hEqg
        exact Nat.lt_irrefl _ (gadgetRank_lt_of_arc hd hx_val hy)
      · exact fun h => halloc_fresh g₁ hx_val
          (by dsimp [mapSrc, mapTgt] at h; exact h ▸ N.snd_mem_verts (hchild_mem m))

/-- Vertex set of `stretchVertexWith`. -/
theorem stretchVertexWith_verts {N : FinDigraph V} {v : V} {d : ℕ} (hd : 3 ≤ d)
    (hv : v ∈ N.verts) (child : Fin d → V)
    (hchild_mem : ∀ m : Fin d, (v, child m) ∈ N.arcs)
    (alloc : GadgetVert → V)
    (halloc_fresh : ∀ g, IsGadgetVert d g → alloc g ∉ N.verts)
    (halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂) :
    (stretchVertexWith N v hd hv child hchild_mem alloc halloc_fresh halloc_inj).verts =
      N.verts ∪ ((gadgetVertList d).map alloc).toFinset := by rfl

/-- Arc set of `stretchVertexWith`. -/
theorem stretchVertexWith_arcs {N : FinDigraph V} {v : V} {d : ℕ} (hd : 3 ≤ d)
    (hv : v ∈ N.verts) (child : Fin d → V)
    (hchild_mem : ∀ m : Fin d, (v, child m) ∈ N.arcs)
    (alloc : GadgetVert → V)
    (halloc_fresh : ∀ g, IsGadgetVert d g → alloc g ∉ N.verts)
    (halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂) :
    (stretchVertexWith N v hd hv child hchild_mem alloc halloc_fresh halloc_inj).arcs =
      (N.arcs \ N.outArcs v) ∪ stretchGadgetArcs v hd child alloc := by rfl

/-- Membership in `stretchGadgetArcs`. -/
theorem mem_stretchGadgetArcs_iff {v : V} {d : ℕ} (hd : 3 ≤ d) {child : Fin d → V}
    {alloc : GadgetVert → V} {e : V × V} :
    e ∈ stretchGadgetArcs v hd child alloc ↔
      ∃ x y, IsValidSrc d x ∧ y ∈ stretchSucc d hd x ∧
        e = (mapSrc v alloc x, mapTgt alloc child y) := by
  unfold stretchGadgetArcs
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons]
  constructor
  · rintro ⟨x, rfl | ⟨g, hg, rfl⟩, y, hy, hEq⟩
    · exact ⟨.inl (), y, trivial, hy, hEq.symm⟩
    · exact ⟨.inr g, y, (mem_gadgetVertList_iff hd).mp hg, hy, hEq.symm⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    rcases x with ⟨⟩ | g
    · exact ⟨.inl (), Or.inl rfl, y, hy, rfl⟩
    · exact ⟨.inr g, Or.inr ⟨g, (mem_gadgetVertList_iff hd).mpr hx, rfl⟩, y, hy, rfl⟩

/-- Explicit data witnessing a single vertex-stretching step `N → N'` at a vertex `v` of
out-degree `d ≥ 3` (Definition 11, `def:str`/`def:strfull`). -/
structure StretchStep (N N' : FinDigraph V) where
  /-- Stretched vertex `v ∈ V(N)`. -/
  v : V
  /-- `v ∈ V(N)`. -/
  hv : v ∈ N.verts
  /-- Out-degree `d = outDeg_N(v) ≥ 3`. -/
  d : ℕ
  /-- `3 ≤ d`. -/
  hd : 3 ≤ d
  /-- Child enumeration `c : Fin d → V` bijecting onto `outNeighbors_N(v)`. -/
  child : Fin d → V
  /-- `child` is injective. -/
  child_inj : Function.Injective child
  /-- `child` maps onto `N.outNeighbors v`. -/
  child_range : ∀ w, w ∈ N.outNeighbors v ↔ ∃ m : Fin d, child m = w
  /-- Fresh gadget vertex allocator. -/
  alloc : GadgetVert → V
  /-- Allocated vertices are fresh for `N`. -/
  alloc_fresh : ∀ g, IsGadgetVert d g → alloc g ∉ N.verts
  /-- Allocator is injective on valid gadget vertices. -/
  alloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂
  /-- `N'` equals `stretchVertexWith` for these parameters. -/
  eq : N' = stretchVertexWith N v hd hv child
    (fun m => mem_outNeighbors.mp ((child_range (child m)).mpr ⟨m, rfl⟩))
    alloc alloc_fresh alloc_inj

/-- Single stretching step relation `IsStretchStep N N'` (Definition 11). -/
@[expose] def IsStretchStep (N N' : FinDigraph V) : Prop :=
  Nonempty (StretchStep N N')

/-- `N'` is a stretched version `str(N)` of `N` if it arises by stretching every vertex of
out-degree `≥ 3` (Definition 11, `main.tex:999-1000, 1427-1428`). -/
structure IsStretched (N' N : FinDigraph V) : Prop where
  /-- Sequence of vertex-stretching steps from `N` to `N'`. -/
  steps : Relation.ReflTransGen IsStretchStep N N'
  /-- Exhaustiveness: every vertex of `N'` has out-degree at most `2`. -/
  maxOutDeg_le : N'.maxOutDeg ≤ 2

/-- In a `StretchStep`, `d = N.outDeg v`. -/
theorem StretchStep.d_eq_outDeg {N N' : FinDigraph V} (hs : StretchStep N N') :
    hs.d = N.outDeg hs.v := by
  have himg : N.outNeighbors hs.v = Finset.univ.image hs.child := by
    ext w; rw [hs.child_range, Finset.mem_image]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, Finset.mem_univ _, hm⟩, fun ⟨m, _, hm⟩ => ⟨m, hm⟩⟩
  rw [outDeg, himg, Finset.card_image_of_injective _ hs.child_inj, Finset.card_fin]

/-- Degree, leaf, and DAG preservation under a single `StretchStep`. -/
theorem StretchStep.preserves {N N' : FinDigraph V} (hs : StretchStep N N') :
    N'.outDeg hs.v = 2 ∧ N'.inDeg hs.v = N.inDeg hs.v ∧
    (∀ z ∈ N.verts, z ≠ hs.v → N'.inDeg z = N.inDeg z ∧ N'.outDeg z = N.outDeg z) ∧
    (∀ g, IsGadgetVert hs.d g →
      (N'.inDeg (hs.alloc g) = 1 ∧ N'.outDeg (hs.alloc g) = 2) ∨
      (N'.inDeg (hs.alloc g) = 2 ∧ N'.outDeg (hs.alloc g) = 1)) ∧
    N'.leaves = N.leaves ∧ (N.IsDAG → N'.IsDAG) := by
  have hchild_mem : ∀ m : Fin hs.d, (hs.v, hs.child m) ∈ N.arcs :=
    fun m => mem_outNeighbors.mp ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩)
  have hv_eq : N'.verts = N.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
    conv_lhs => rw [hs.eq]
    exact stretchVertexWith_verts ..
  have ha_eq : N'.arcs = (N.arcs \ N.outArcs hs.v) ∪
      stretchGadgetArcs hs.v hs.hd hs.child hs.alloc := by
    conv_lhs => rw [hs.eq]
    exact stretchVertexWith_arcs ..
  have hmapSrc_inj : ∀ {x₁ x₂}, IsValidSrc hs.d x₁ → IsValidSrc hs.d x₂ →
      mapSrc hs.v hs.alloc x₁ = mapSrc hs.v hs.alloc x₂ → x₁ = x₂ := by
    rintro (⟨⟩ | g₁) (⟨⟩ | g₂) h1 h2 hEq
    · rfl
    · dsimp [mapSrc] at hEq; exact absurd (hEq ▸ hs.hv) (hs.alloc_fresh g₂ h2)
    · dsimp [mapSrc] at hEq; exact absurd (hEq.symm ▸ hs.hv) (hs.alloc_fresh g₁ h1)
    · exact congrArg Sum.inr (hs.alloc_inj g₁ g₂ h1 h2 hEq)
  have hmapTgt_inj : ∀ {y₁ y₂}, IsValidTgt hs.d y₁ → IsValidTgt hs.d y₂ →
      mapTgt hs.alloc hs.child y₁ = mapTgt hs.alloc hs.child y₂ → y₁ = y₂ := by
    rintro (g₁ | m₁) (g₂ | m₂) h1 h2 hEq
    · exact congrArg Sum.inl (hs.alloc_inj g₁ g₂ h1 h2 hEq)
    · dsimp [mapTgt] at hEq
      exact absurd (hEq ▸ N.snd_mem_verts (hchild_mem m₂)) (hs.alloc_fresh g₁ h1)
    · dsimp [mapTgt] at hEq
      exact absurd (hEq.symm ▸ N.snd_mem_verts (hchild_mem m₁)) (hs.alloc_fresh g₂ h2)
    · exact congrArg Sum.inr (hs.child_inj hEq)
  have hout_valid : ∀ x, IsValidSrc hs.d x →
      N'.outNeighbors (mapSrc hs.v hs.alloc x) =
        ((stretchSucc hs.d hs.hd x).map (mapTgt hs.alloc hs.child)).toFinset := by
    intro x hx
    ext w
    rw [mem_outNeighbors, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro (h1 | ⟨x', y, hx', hy, hEq⟩)
      · obtain ⟨hN, hno⟩ := Finset.mem_sdiff.mp h1
        rcases x with ⟨⟩ | g
        · exact absurd (mem_outArcs.mpr ⟨hN, rfl⟩) hno
        · exact absurd (N.fst_mem_verts hN) (hs.alloc_fresh g hx)
      · obtain ⟨hxEq, hyEq⟩ := Prod.mk.inj hEq
        have := hmapSrc_inj hx hx' hxEq
        subst this
        exact ⟨y, hy, hyEq.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact Or.inr ⟨x, y, hx, hy, rfl⟩
  have hin_gadget : ∀ g, IsGadgetVert hs.d g →
      N'.inNeighbors (hs.alloc g) =
        ((stretchPred hs.d (.inl g)).map (mapSrc hs.v hs.alloc)).toFinset := by
    intro g hg
    ext w
    rw [mem_inNeighbors, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro (h1 | ⟨x, y, hx, hy, hEq⟩)
      · exact absurd (N.snd_mem_verts (Finset.mem_sdiff.mp h1).1) (hs.alloc_fresh g hg)
      · obtain ⟨hxEq, hyEq⟩ := Prod.mk.inj hEq
        have hy' := stretchSucc_valid hs.hd hx hy
        have := hmapTgt_inj (y₁ := .inl g) hg hy' hyEq
        subst this
        exact ⟨x, (mem_stretchSucc_iff_mem_stretchPred hs.hd hx (y := .inl g) hg).mp hy, hxEq.symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := stretchPred_valid hs.hd (y := .inl g) hg hx
      exact Or.inr ⟨x, .inl g, hx',
        (mem_stretchSucc_iff_mem_stretchPred hs.hd hx' (y := .inl g) hg).mpr hx, rfl⟩
  have hout_card : ∀ x, IsValidSrc hs.d x →
      N'.outDeg (mapSrc hs.v hs.alloc x) = (stretchSucc hs.d hs.hd x).length := by
    intro x hx
    rw [outDeg, hout_valid x hx, List.toFinset_card_of_nodup]
    · rw [List.length_map]
    · refine (stretchSucc_nodup hs.hd hx).map_on fun y₁ hy₁ y₂ hy₂ hEq =>
        hmapTgt_inj (stretchSucc_valid hs.hd hx hy₁) (stretchSucc_valid hs.hd hx hy₂) hEq
  have hin_gadget_card : ∀ g, IsGadgetVert hs.d g →
      N'.inDeg (hs.alloc g) = (stretchPred hs.d (.inl g)).length := by
    intro g hg
    rw [inDeg, hin_gadget g hg, List.toFinset_card_of_nodup]
    · rw [List.length_map]
    · refine (stretchPred_nodup hs.hd (y := .inl g) hg).map_on fun x₁ hx₁ x₂ hx₂ hEq =>
        hmapSrc_inj (stretchPred_valid hs.hd (y := .inl g) hg hx₁)
          (stretchPred_valid hs.hd (y := .inl g) hg hx₂) hEq
  have houtv : N'.outDeg hs.v = 2 := by
    have := hout_card (.inl ()) trivial
    simpa [mapSrc, stretchSucc] using this
  have hin_old : ∀ z ∈ N.verts, N'.inDeg z = N.inDeg z := by
    intro z hz
    by_cases hch : z ∈ N.outNeighbors hs.v
    · obtain ⟨m, rfl⟩ := (hs.child_range z).mp hch
      obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp (child_pred_length m)
      have hp_mem : p ∈ stretchPred hs.d (.inr m) := hp ▸ List.mem_singleton_self p
      have hp_val : IsValidSrc hs.d p := stretchPred_valid hs.hd (y := .inr m) trivial hp_mem
      have hp_not_N : mapSrc hs.v hs.alloc p ∉ N.verts := by
        rcases p with ⟨⟩ | g
        · exfalso
          have := (mem_stretchSucc_iff_mem_stretchPred hs.hd (x := .inl ()) trivial
            (y := .inr m) trivial).mpr hp_mem
          simp [stretchSucc] at this
        · exact hs.alloc_fresh g hp_val
      have hne : N'.inNeighbors (hs.child m) =
          insert (mapSrc hs.v hs.alloc p) ((N.inNeighbors (hs.child m)).erase hs.v) := by
        ext w
        rw [mem_inNeighbors, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff,
          Finset.mem_insert, Finset.mem_erase, mem_inNeighbors]
        constructor
        · rintro (h1 | ⟨x, y, hx, hy, hEq⟩)
          · obtain ⟨hN, hno⟩ := Finset.mem_sdiff.mp h1
            exact Or.inr ⟨fun hwv => hno (mem_outArcs.mpr ⟨hN, hwv⟩), hN⟩
          · obtain ⟨rfl, hyEq⟩ := Prod.mk.inj hEq
            have hy' := stretchSucc_valid hs.hd hx hy
            have := hmapTgt_inj (y₁ := .inr m) trivial hy' hyEq
            subst this
            have hx_pred : x ∈ stretchPred hs.d (.inr m) :=
              (mem_stretchSucc_iff_mem_stretchPred hs.hd hx (y := .inr m) trivial).mp hy
            rw [hp, List.mem_singleton] at hx_pred
            exact Or.inl (hx_pred ▸ rfl)
        · rintro (rfl | ⟨hwv, hN⟩)
          · exact Or.inr ⟨p, .inr m, hp_val,
              (mem_stretchSucc_iff_mem_stretchPred hs.hd hp_val (y := .inr m) trivial).mpr hp_mem,
              rfl⟩
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hN, fun h => hwv (mem_outArcs.mp h).2⟩)
      have hnot : mapSrc hs.v hs.alloc p ∉ (N.inNeighbors (hs.child m)).erase hs.v := fun h =>
        hp_not_N (N.fst_mem_verts (mem_inNeighbors.mp (Finset.mem_erase.mp h).2))
      have hvm : hs.v ∈ N.inNeighbors (hs.child m) := mem_inNeighbors.mpr (hchild_mem m)
      rw [inDeg, hne, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hvm]
      have hpos : 0 < (N.inNeighbors (hs.child m)).card := Finset.card_pos.mpr ⟨hs.v, hvm⟩
      unfold inDeg; omega
    · have hne : N'.inNeighbors z = N.inNeighbors z := by
        ext w
        rw [mem_inNeighbors, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff, mem_inNeighbors]
        constructor
        · rintro (h1 | ⟨x, y, hx, hy, hEq⟩)
          · exact (Finset.mem_sdiff.mp h1).1
          · obtain ⟨rfl, hyEq⟩ := Prod.mk.inj hEq
            have hy' := stretchSucc_valid hs.hd hx hy
            rcases y with g | m
            · dsimp [mapTgt] at hyEq; exact absurd (hyEq ▸ hz) (hs.alloc_fresh g hy')
            · exact absurd ((hs.child_range z).mpr ⟨m, hyEq.symm⟩) hch
        · intro hN
          exact Or.inl (Finset.mem_sdiff.mpr ⟨hN, fun h =>
            hch (mem_outNeighbors.mpr ((mem_outArcs.mp h).2 ▸ hN))⟩)
      rw [inDeg, hne]; rfl
  have hout_other : ∀ z ∈ N.verts, z ≠ hs.v → N'.outDeg z = N.outDeg z := by
    intro z hz hzv
    have hne : N'.outNeighbors z = N.outNeighbors z := by
      ext w
      rw [mem_outNeighbors, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff, mem_outNeighbors]
      constructor
      · rintro (h1 | ⟨x, y, hx, hy, hEq⟩)
        · exact (Finset.mem_sdiff.mp h1).1
        · obtain ⟨hxEq, rfl⟩ := Prod.mk.inj hEq
          rcases x with ⟨⟩ | g
          · exact absurd hxEq hzv
          · dsimp [mapSrc] at hxEq; exact absurd (hxEq ▸ hz) (hs.alloc_fresh g hx)
      · intro hN
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hN, fun h => hzv (mem_outArcs.mp h).2⟩)
    rw [outDeg, hne]; rfl
  have hg_deg : ∀ g, IsGadgetVert hs.d g →
      (N'.inDeg (hs.alloc g) = 1 ∧ N'.outDeg (hs.alloc g) = 2) ∨
      (N'.inDeg (hs.alloc g) = 2 ∧ N'.outDeg (hs.alloc g) = 1) := by
    intro g hg
    have ho := hout_card (.inr g) hg
    dsimp [mapSrc] at ho
    rw [hin_gadget_card g hg, ho]
    exact gadget_deg_trichotomy hs.hd hg
  have hleaves : N'.leaves = N.leaves := by
    ext z
    rw [mem_leaves, mem_leaves, hv_eq, Finset.mem_union]
    constructor
    · rintro ⟨hzN | hzg, hout0⟩
      · by_cases hzv : z = hs.v
        · subst hzv; omega
        · exact ⟨hzN, hout_other z hzN hzv ▸ hout0⟩
      · simp only [List.mem_toFinset, List.mem_map] at hzg
        obtain ⟨g, hg, rfl⟩ := hzg
        rcases hg_deg g ((mem_gadgetVertList_iff hs.hd).mp hg) with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
    · rintro ⟨hzN, hout0⟩
      have hzv : z ≠ hs.v := by
        rintro rfl
        have := hs.d_eq_outDeg; have := hs.hd; omega
      exact ⟨Or.inl hzN, (hout_other z hzN hzv).trans hout0⟩
  have hdag_imp : N.IsDAG → N'.IsDAG := by
    intro hD
    refine ⟨⟨hs.v, hv_eq ▸ Finset.mem_union_left _ hs.hv⟩, fun y hy => ?_⟩
    have hstep : ∀ {a b}, Relation.TransGen N'.toDigraph.Adj a b →
        (∀ g₁, IsGadgetVert hs.d g₁ → a = hs.alloc g₁ →
          (∃ g₂, IsGadgetVert hs.d g₂ ∧ b = hs.alloc g₂ ∧
            gadgetRank hs.d g₁ < gadgetRank hs.d g₂) ∨
          (b ∈ N.verts ∧ Relation.TransGen N.toDigraph.Adj hs.v b)) ∧
        (a ∈ N.verts →
          (b ∈ N.verts ∧ Relation.TransGen N.toDigraph.Adj a b) ∨
          (∃ g₂, IsGadgetVert hs.d g₂ ∧ b = hs.alloc g₂ ∧
            Relation.ReflTransGen N.toDigraph.Adj a hs.v)) := by
      intro a b hab
      induction hab with
      | @single b h =>
        rw [toDigraph_adj, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at h
        rcases h with h1 | ⟨x, y', hx, hy', hEq⟩
        · have hN := (Finset.mem_sdiff.mp h1).1
          refine ⟨fun g₁ hg₁ ha => absurd (ha ▸ N.fst_mem_verts hN) (hs.alloc_fresh g₁ hg₁),
            fun _ => Or.inl ⟨N.snd_mem_verts hN, Relation.TransGen.single hN⟩⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          have hy_val := stretchSucc_valid hs.hd hx hy'
          rcases x with ⟨⟩ | g₁ <;> rcases y' with g₂ | m
          · refine ⟨fun g₁ hg₁ ha => absurd (ha ▸ hs.hv) (hs.alloc_fresh g₁ hg₁),
              fun _ => Or.inr ⟨g₂, hy_val, rfl, .refl⟩⟩
          · refine ⟨fun g₁ hg₁ ha => absurd (ha ▸ hs.hv) (hs.alloc_fresh g₁ hg₁),
              fun _ => Or.inl ⟨N.snd_mem_verts (hchild_mem m),
                Relation.TransGen.single (hchild_mem m)⟩⟩
          · refine ⟨fun g₀ hg₀ ha => ?_, fun ha => absurd ha (hs.alloc_fresh g₁ hx)⟩
            dsimp [mapSrc] at ha
            have := hs.alloc_inj g₀ g₁ hg₀ hx ha.symm
            subst this
            exact Or.inl ⟨g₂, hy_val, rfl, gadgetRank_lt_of_arc hs.hd hx hy'⟩
          · refine ⟨fun g₀ hg₀ ha => ?_, fun ha => absurd ha (hs.alloc_fresh g₁ hx)⟩
            exact Or.inr ⟨N.snd_mem_verts (hchild_mem m),
              Relation.TransGen.single (hchild_mem m)⟩
      | @tail b c _ hbc ih =>
        rw [toDigraph_adj, ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at hbc
        rcases hbc with h1 | ⟨x, y', hx, hy', hEq⟩
        · have hN := (Finset.mem_sdiff.mp h1).1
          refine ⟨fun g₁ hg₁ ha => ?_, fun ha => ?_⟩
          · rcases ih.1 g₁ hg₁ ha with ⟨g₂, hg₂, hb, _⟩ | ⟨_, htr⟩
            · exact absurd (hb ▸ N.fst_mem_verts hN) (hs.alloc_fresh g₂ hg₂)
            · exact Or.inr ⟨N.snd_mem_verts hN, htr.tail hN⟩
          · rcases ih.2 ha with ⟨_, htr⟩ | ⟨g₂, hg₂, hb, _⟩
            · exact Or.inl ⟨N.snd_mem_verts hN, htr.tail hN⟩
            · exact absurd (hb ▸ N.fst_mem_verts hN) (hs.alloc_fresh g₂ hg₂)
        · obtain ⟨hbEq, rfl⟩ := Prod.mk.inj hEq
          have hy_val := stretchSucc_valid hs.hd hx hy'
          rcases x with ⟨⟩ | g₂ <;> rcases y' with g₃ | m
          · dsimp [mapSrc, mapTgt] at hbEq ⊢
            refine ⟨fun g₁ hg₁ ha => ?_, fun ha => ?_⟩
            · rcases ih.1 g₁ hg₁ ha with ⟨g', hg', hb', _⟩ | ⟨_, htr⟩
              · exact absurd (hb'.symm.trans hbEq ▸ hs.hv) (hs.alloc_fresh g' hg')
              · exact absurd (hbEq ▸ htr) (hD.acyclic hs.v)
            · rcases ih.2 ha with ⟨_, htr⟩ | ⟨g', hg', hb', _⟩
              · exact Or.inr ⟨g₃, hy_val, rfl, (hbEq ▸ htr).to_reflTransGen⟩
              · exact absurd (hb'.symm.trans hbEq ▸ hs.hv) (hs.alloc_fresh g' hg')
          · dsimp [mapSrc, mapTgt] at hbEq ⊢
            refine ⟨fun g₁ hg₁ ha => ?_, fun ha => ?_⟩
            · rcases ih.1 g₁ hg₁ ha with ⟨g', hg', hb', _⟩ | ⟨_, htr⟩
              · exact absurd (hb'.symm.trans hbEq ▸ hs.hv) (hs.alloc_fresh g' hg')
              · exact absurd (hbEq ▸ htr) (hD.acyclic hs.v)
            · rcases ih.2 ha with ⟨_, htr⟩ | ⟨g', hg', hb', _⟩
              · exact Or.inl ⟨N.snd_mem_verts (hchild_mem m), (hbEq ▸ htr).tail (hchild_mem m)⟩
              · exact absurd (hb'.symm.trans hbEq ▸ hs.hv) (hs.alloc_fresh g' hg')
          · dsimp [mapSrc, mapTgt] at hbEq ⊢
            refine ⟨fun g₁ hg₁ ha => ?_, fun ha => ?_⟩
            · rcases ih.1 g₁ hg₁ ha with ⟨g', hg', hb', hlt⟩ | ⟨hbN, _⟩
              · have := hs.alloc_inj g' g₂ hg' hx (hb'.symm.trans hbEq)
                subst this
                exact Or.inl ⟨g₃, hy_val, rfl, hlt.trans (gadgetRank_lt_of_arc hs.hd hx hy')⟩
              · exact absurd (hbEq ▸ hbN) (hs.alloc_fresh g₂ hx)
            · rcases ih.2 ha with ⟨hbN, _⟩ | ⟨_, _, _, hr⟩
              · exact absurd (hbEq ▸ hbN) (hs.alloc_fresh g₂ hx)
              · exact Or.inr ⟨g₃, hy_val, rfl, hr⟩
          · dsimp [mapSrc, mapTgt] at hbEq ⊢
            refine ⟨fun g₁ hg₁ ha => ?_, fun ha => ?_⟩
            · rcases ih.1 g₁ hg₁ ha with ⟨_, _, _, _⟩ | ⟨hbN, _⟩
              · exact Or.inr ⟨N.snd_mem_verts (hchild_mem m),
                  Relation.TransGen.single (hchild_mem m)⟩
              · exact absurd (hbEq ▸ hbN) (hs.alloc_fresh g₂ hx)
            · rcases ih.2 ha with ⟨hbN, _⟩ | ⟨_, _, _, hr⟩
              · exact absurd (hbEq ▸ hbN) (hs.alloc_fresh g₂ hx)
              · exact Or.inl ⟨N.snd_mem_verts (hchild_mem m),
                  Relation.TransGen.tail'_iff.mpr ⟨hs.v, hr, hchild_mem m⟩⟩
    have hyV : y ∈ N'.verts := by
      cases hy with
      | single h => exact N'.fst_mem_verts h
      | tail _ h => exact N'.snd_mem_verts h
    rw [hv_eq, Finset.mem_union] at hyV
    rcases hyV with hyN | hyg
    · rcases (hstep hy).2 hyN with ⟨_, htr⟩ | ⟨g, hg, hEq, _⟩
      · exact hD.acyclic y htr
      · exact hs.alloc_fresh g hg (hEq ▸ hyN)
    · simp only [List.mem_toFinset, List.mem_map] at hyg
      obtain ⟨g, hg, rfl⟩ := hyg
      have hg' := (mem_gadgetVertList_iff hs.hd).mp hg
      rcases (hstep hy).1 g hg' rfl with ⟨g₂, hg₂, hEq, hlt⟩ | ⟨hyN, _⟩
      · have := hs.alloc_inj g g₂ hg' hg₂ hEq
        subst this
        exact Nat.lt_irrefl _ hlt
      · exact hs.alloc_fresh g hg' hyN
  exact ⟨houtv, hin_old hs.v hs.hv,
    fun z hz hzv => ⟨hin_old z hz, hout_other z hz hzv⟩, hg_deg, hleaves, hdag_imp⟩

/-- A single stretching step preserves `IsNetwork` and `leaves`. -/
theorem StretchStep.isNetwork {N N' : FinDigraph V} (hs : StretchStep N N') (hN : N.IsNetwork) :
    N'.IsNetwork ∧ N'.leaves = N.leaves := by
  have ⟨houtv, hinv, hother, hg_deg, hleaves, hdag_imp⟩ := hs.preserves
  have hv_eq : N'.verts = N.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
    conv_lhs => rw [hs.eq]
    exact stretchVertexWith_verts ..
  have hdag := hdag_imp hN.isDAG
  have hroot : N'.IsRooted := by
    refine ⟨N.root hN.isRooted, ⟨hv_eq ▸ Finset.mem_union_left _ (N.root_mem_verts hN.isRooted),
      by
        by_cases hrv : N.root hN.isRooted = hs.v
        · rw [hrv, hinv, ← hrv]; exact N.inDeg_root hN.isRooted
        · rw [(hother _ (N.root_mem_verts hN.isRooted) hrv).1]; exact N.inDeg_root hN.isRooted⟩,
      ?_⟩
    rintro r ⟨hrv, hrin⟩
    rw [hv_eq, Finset.mem_union] at hrv
    rcases hrv with hrN | hrg
    · have hrin' : N.inDeg r = 0 := by
        by_cases h : r = hs.v
        · rw [h] at hrin ⊢; omega
        · rw [(hother r hrN h).1] at hrin; exact hrin
      exact N.eq_root_of_isRoot hN.isRooted ⟨hrN, hrin'⟩
    · simp only [List.mem_toFinset, List.mem_map] at hrg
      obtain ⟨g, hg, rfl⟩ := hrg
      rcases hg_deg g ((mem_gadgetVertList_iff hs.hd).mp hg) with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega
  have hreq : N'.root hroot = N.root hN.isRooted := by
    symm
    exact N'.eq_root_of_isRoot hroot
      ⟨hv_eq ▸ Finset.mem_union_left _ (N.root_mem_verts hN.isRooted), by
        by_cases hrv : N.root hN.isRooted = hs.v
        · rw [hrv, hinv, ← hrv]; exact N.inDeg_root hN.isRooted
        · rw [(hother _ (N.root_mem_verts hN.isRooted) hrv).1]; exact N.inDeg_root hN.isRooted⟩
  refine ⟨⟨hdag, hroot, ?_, ?_⟩, hleaves⟩
  · rw [hreq]
    by_cases hrv : N.root hN.isRooted = hs.v
    · rw [hrv, houtv]
    · rw [(hother _ (N.root_mem_verts hN.isRooted) hrv).2]; exact hN.root_outDeg
  · intro z hz hzne
    rw [hreq] at hzne
    rw [hv_eq, Finset.mem_union] at hz
    rcases hz with hzN | hzg
    · by_cases hzv : z = hs.v
      · subst hzv
        rcases hN.nonroot_deg hs.v hzN hzne with ⟨hi, _⟩ | ⟨ho, _⟩
        · left; exact ⟨by omega, by omega⟩
        · have := hs.d_eq_outDeg; have := hs.hd; omega
      · rw [(hother z hzN hzv).1, (hother z hzN hzv).2]
        exact hN.nonroot_deg z hzN hzne
    · simp only [List.mem_toFinset, List.mem_map] at hzg
      obtain ⟨g, hg, rfl⟩ := hzg
      rcases hg_deg g ((mem_gadgetVertList_iff hs.hd).mp hg) with ⟨hi, ho⟩ | ⟨hi, ho⟩
      · left; exact ⟨hi, by omega⟩
      · right; exact ⟨ho, by omega⟩

/-- `IsStretchStep` preserves `IsNetwork` and `leaves`. -/
theorem IsStretchStep.isNetwork {N N' : FinDigraph V} (hs : IsStretchStep N N')
    (hN : N.IsNetwork) : N'.IsNetwork ∧ N'.leaves = N.leaves := by
  obtain ⟨hs⟩ := hs
  exact hs.isNetwork hN

/-- Every stretched network `N'` of a network `N` is a network with `maxOutDeg ≤ 2` and the same
leaves. -/
theorem IsStretched.isNetwork {N' N : FinDigraph V} (hs : IsStretched N' N) (hN : N.IsNetwork) :
    N'.IsNetwork ∧ N'.leaves = N.leaves ∧ N'.maxOutDeg ≤ 2 := by
  have hsteps := hs.steps
  have haux : ∀ {A B : FinDigraph V}, A.IsNetwork → Relation.ReflTransGen IsStretchStep A B →
      B.IsNetwork ∧ B.leaves = A.leaves := by
    intro A B hA h
    induction h with
    | refl => exact ⟨hA, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨h1, hL1⟩ := ih
      obtain ⟨h2, hL2⟩ := hstep.isNetwork h1
      exact ⟨h2, hL2.trans hL1⟩
  obtain ⟨h1, h2⟩ := haux hN hsteps
  exact ⟨h1, h2, hs.maxOutDeg_le⟩

/-! ### Existence of Stretched Networks -/

omit [DecidableEq V] in
/-- Any duplicate-free list `L` of `GadgetVert` can be mapped injectively into an infinite type `V`
avoiding any forbidden `Finset V`. -/
theorem exists_fresh_inj_of_list [Infinite V] (forb : Finset V) (L : List GadgetVert)
    (hnd : L.Nodup) :
    ∃ f : GadgetVert → V, (∀ g ∈ L, f g ∉ forb) ∧
      (∀ g₁ ∈ L, ∀ g₂ ∈ L, f g₁ = f g₂ → g₁ = g₂) := by
  classical
  induction L generalizing forb with
  | nil =>
    refine ⟨fun _ => Classical.arbitrary V, ?_, ?_⟩ <;> simp
  | cons a t ih =>
    obtain ⟨ha, hnd_t⟩ := List.nodup_cons.mp hnd
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset forb
    obtain ⟨f', hf'_fresh, hf'_inj⟩ := ih (insert x forb) hnd_t
    refine ⟨fun g => if g = a then x else f' g, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hgt
      · simp only [↓reduceIte]; exact hx
      · have hga : g ≠ a := fun h => ha (h ▸ hgt)
        simp only [hga, ↓reduceIte]
        exact fun h => hf'_fresh g hgt (Finset.mem_insert_of_mem h)
    · intro g₁ hg₁ g₂ hg₂ hEq
      rcases List.mem_cons.mp hg₁ with rfl | h1 <;> rcases List.mem_cons.mp hg₂ with rfl | h2
      · rfl
      · have hne : g₂ ≠ g₁ := fun h => ha (h ▸ h2)
        simp only [↓reduceIte, hne] at hEq
        exact absurd (hEq ▸ Finset.mem_insert_self x forb) (hf'_fresh g₂ h2)
      · have hne : g₁ ≠ g₂ := fun h => ha (h ▸ h1)
        simp only [↓reduceIte, hne] at hEq
        exact absurd (hEq.symm ▸ Finset.mem_insert_self x forb) (hf'_fresh g₁ h1)
      · have h1' : g₁ ≠ a := fun h => ha (h ▸ h1)
        have h2' : g₂ ≠ a := fun h => ha (h ▸ h2)
        simp only [h1', h2', ↓reduceIte] at hEq
        exact hf'_inj g₁ h1 g₂ h2 hEq

/-- Every finite digraph on an infinite vertex type admits a stretched digraph `IsStretched N' N`
whose new vertices avoid any given forbidden finset `F`. -/
theorem exists_isStretched_disjoint [Infinite V] (N : FinDigraph V) (F : Finset V) :
    ∃ N' : FinDigraph V, IsStretched N' N ∧ Disjoint (N'.verts \ N.verts) F := by
  induction hcnt : (N.verts.filter fun v => 3 ≤ N.outDeg v).card using Nat.strong_induction_on
      generalizing N with
  | ind k ih =>
    by_cases hle : N.maxOutDeg ≤ 2
    · exact ⟨N, ⟨.refl, hle⟩, by simp⟩
    · have hex : ∃ v ∈ N.verts, 3 ≤ N.outDeg v := by
        by_contra h
        push Not at h
        exact hle (Finset.sup_le fun v hv => Nat.le_of_lt_succ (h v hv))
      obtain ⟨v, hv, hd⟩ := hex
      set d := N.outDeg v
      obtain ⟨L, hL_nd, hL_mem⟩ : ∃ L : List V, L.Nodup ∧ ∀ w, w ∈ L ↔ w ∈ N.outNeighbors v :=
        ⟨(N.outNeighbors v).toList, Finset.nodup_toList _, fun w => Finset.mem_toList⟩
      have hL_len : L.length = d := by
        have h1 : L.toFinset = N.outNeighbors v := by
          ext w; rw [List.mem_toFinset, hL_mem]
        rw [← List.toFinset_card_of_nodup hL_nd, h1]; rfl
      let child : Fin d → V := fun m => L.get (m.cast hL_len.symm)
      have hchild_inj : Function.Injective child := fun m₁ m₂ hEq => by
        have h := (List.Nodup.get_inj_iff hL_nd).mp hEq
        exact Fin.ext (by simpa using congrArg Fin.val h)
      have hchild_range : ∀ w, w ∈ N.outNeighbors v ↔ ∃ m : Fin d, child m = w := by
        intro w
        rw [← hL_mem, List.mem_iff_get]
        exact ⟨fun ⟨m, hm⟩ => ⟨m.cast hL_len, hm⟩, fun ⟨m, hm⟩ => ⟨m.cast hL_len.symm, hm⟩⟩
      obtain ⟨alloc, halloc_fresh', halloc_inj'⟩ :=
        exists_fresh_inj_of_list (N.verts ∪ F) (gadgetVertList d) gadgetVertList_nodup
      have halloc_fresh : ∀ g, IsGadgetVert d g → alloc g ∉ N.verts := fun g hg h =>
        halloc_fresh' g ((mem_gadgetVertList_iff hd).mpr hg) (Finset.mem_union_left _ h)
      have halloc_notF : ∀ g, IsGadgetVert d g → alloc g ∉ F := fun g hg h =>
        halloc_fresh' g ((mem_gadgetVertList_iff hd).mpr hg) (Finset.mem_union_right _ h)
      have halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ →
          alloc g₁ = alloc g₂ → g₁ = g₂ := fun g₁ g₂ h1 h2 =>
        halloc_inj' g₁ ((mem_gadgetVertList_iff hd).mpr h1) g₂ ((mem_gadgetVertList_iff hd).mpr h2)
      let N₁ := stretchVertexWith N v hd hv child
        (fun m => mem_outNeighbors.mp ((hchild_range (child m)).mpr ⟨m, rfl⟩))
        alloc halloc_fresh halloc_inj
      let hstep : StretchStep N N₁ :=
        ⟨v, hv, d, hd, child, hchild_inj, hchild_range, alloc, halloc_fresh, halloc_inj, rfl⟩
      have ⟨houtv, _, hother, hg_deg, _, _⟩ := hstep.preserves
      have hN₁_verts : N₁.verts = N.verts ∪ ((gadgetVertList d).map alloc).toFinset :=
        stretchVertexWith_verts ..
      have hfilter_eq : (N₁.verts.filter fun z => 3 ≤ N₁.outDeg z) =
          (N.verts.filter fun z => 3 ≤ N.outDeg z).erase v := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, hN₁_verts, Finset.mem_union]
        constructor
        · rintro ⟨hzN | hzg, hge3⟩
          · by_cases hzv : z = v
            · subst z; change N₁.outDeg v = 2 at houtv; omega
            · exact ⟨hzv, hzN, (hother z hzN hzv).2 ▸ hge3⟩
          · simp only [List.mem_toFinset, List.mem_map] at hzg
            obtain ⟨g, hg, rfl⟩ := hzg
            have hgd := hg_deg g ((mem_gadgetVertList_iff hd).mp hg)
            change (N₁.inDeg (alloc g) = 1 ∧ N₁.outDeg (alloc g) = 2) ∨
              (N₁.inDeg (alloc g) = 2 ∧ N₁.outDeg (alloc g) = 1) at hgd
            rcases hgd with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
        · rintro ⟨hzv, hzN, hge3⟩
          exact ⟨Or.inl hzN, (hother z hzN hzv).2.symm ▸ hge3⟩
      have hlt : (N₁.verts.filter fun z => 3 ≤ N₁.outDeg z).card < k := by
        rw [hfilter_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, hd⟩), ← hcnt]
        exact Nat.pred_lt (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩⟩).ne'
      obtain ⟨N', hstr', hdisj'⟩ := ih _ hlt N₁ rfl
      refine ⟨N', ⟨Relation.ReflTransGen.head ⟨hstep⟩ hstr'.steps, hstr'.maxOutDeg_le⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro z hz hzF
      obtain ⟨hzN', hzNotN⟩ := Finset.mem_sdiff.mp hz
      by_cases hzN₁ : z ∈ N₁.verts
      · change z ∈ N.verts ∪ ((gadgetVertList d).map alloc).toFinset at hzN₁
        rcases Finset.mem_union.mp hzN₁ with h1 | h2
        · exact hzNotN h1
        · simp only [List.mem_toFinset, List.mem_map] at h2
          obtain ⟨g, hg, rfl⟩ := h2
          exact halloc_notF g ((mem_gadgetVertList_iff hd).mp hg) hzF
      · exact Finset.disjoint_left.mp hdisj' (Finset.mem_sdiff.mpr ⟨hzN', hzN₁⟩) hzF

/-- Canonical stretched network `str(N)` on an infinite vertex type `V`. -/
noncomputable def stretchNetwork [Infinite V] (N : FinDigraph V) : FinDigraph V :=
  (exists_isStretched_disjoint N ∅).choose

/-- `stretchNetwork N` satisfies `IsStretched (stretchNetwork N) N`. -/
theorem isStretched_stretchNetwork [Infinite V] (N : FinDigraph V) :
    IsStretched (stretchNetwork N) N :=
  (exists_isStretched_disjoint N ∅).choose_spec.1

end NetworkStretch

end Papers.arxiv_2511_20771
