module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Akitaya, Matias Korman, Frederick
   Stock, "Input-Sensitive Reconfiguration of Sliding Cubes", arXiv:2507.04170,
   https://arxiv.org/abs/2507.04170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04170.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Boundary Face Graph, Surface Area Bound, and Discrete Ray-Parity Separation

Develops the 4-regular boundary face graph on `boundaryFaces D` for a connected 3D cube
configuration `D`, proves the polycube surface-area upper bound `|boundaryFaces D| ≤ 4|D| + 2`
(`main.tex:310`), and establishes via a discrete $\mathbb{Z}/2$
ray-parity argument that all boundary faces bordering the same connected component of `ℤ³ \ D`
(either the exterior `Ω(D)` or any bounded cavity `H`) form a single connected component of
valid single-module surface moves.

## Main definitions

- `allDirFinset`, `boundaryFaces`: the finite set of exposed faces `(a, d)` (`a ∈ D`,
  `d.step a ∉ D`).
- `faceStep`, `FaceAdj`: the symmetric 4-regular surface-transition graph (0-move concave
  corner, 1-move flat slide, 1-move convex transition).

## Main results

- `card_boundaryFaces_le`: for any connected `D`, `(boundaryFaces D).card ≤ 4 * D.card + 2`.
- `faceAdj_connected_of_sameEmptyComp`: for any connected `D`, any two boundary faces touching
  the same connected component of `ℤ³ \ D` are connected in `FaceAdj D`.
- `trace_of_faceAdj_closed`: any two faces in a `FaceAdj D`-closed subset `S ⊆ boundaryFaces D`
  that are `FaceAdj D`-reachable admit a valid single-module reconfiguration trace of length
  at most `S.card` whose moving cell stays inside the empty cells of `S`.
-/

public section

namespace Papers.arxiv_2507_04170

/-- The `Finset` of all six cardinal directions. -/
def allDirFinset : Finset Dir := {.posX, .negX, .posY, .negY, .posZ, .negZ}

/-- Every direction belongs to `allDirFinset`. -/
theorem mem_allDirFinset (d : Dir) : d ∈ allDirFinset := by
  cases d <;> simp [allDirFinset]

/-- There are exactly six cardinal directions. -/
theorem card_allDirFinset : allDirFinset.card = 6 := by decide

/-- The finite set of boundary faces `(a, d)` of `D`, where `a ∈ D` and `d.step a ∉ D`. -/
def boundaryFaces (D : Config) : Finset (Cell × Dir) :=
  (D ×ˢ allDirFinset).filter (fun f ↦ f.2.step f.1 ∉ D)

/-- Membership characterization for `boundaryFaces`. -/
theorem mem_boundaryFaces (D : Config) (f : Cell × Dir) :
    f ∈ boundaryFaces D ↔ f.1 ∈ D ∧ f.2.step f.1 ∉ D := by
  simp [boundaryFaces, mem_allDirFinset]

/-- Every connected `n`-cube configuration has at most `4n + 2` boundary faces
(`main.tex:310`). -/
theorem card_boundaryFaces_le {D : Config} (hD : IsConnected D) :
    (boundaryFaces D).card ≤ 4 * D.card + 2 := by
  suffices h : ∀ n : ℕ, ∀ C : Config, C.card = n → IsConnected C →
      (boundaryFaces C).card ≤ 4 * n + 2 by
    exact h D.card D rfl hD
  intro n
  induction n with
  | zero =>
    intro C hcard hC
    obtain ⟨x, hx⟩ := hC.nonempty
    have : 0 < C.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ n ih =>
    intro C hcard hC
    cases n with
    | zero =>
      have hsub : boundaryFaces C ⊆ C ×ˢ allDirFinset := Finset.filter_subset _ _
      calc (boundaryFaces C).card ≤ (C ×ˢ allDirFinset).card := Finset.card_le_card hsub
        _ = C.card * allDirFinset.card := Finset.card_product C allDirFinset
        _ = 1 * 6 := by rw [hcard, card_allDirFinset]
        _ ≤ 4 * 1 + 2 := by omega
    | succ k =>
      obtain ⟨m, hmC, hna⟩ := hC.exists_nonarticulate_of_two_le (by omega)
      have hCer_conn : IsConnected (C.erase m) := ((isNonarticulate_iff C m).mp hna).2
      set C' : Config := C.erase m
      have hC'_card : C'.card = k + 1 := by
        rw [Finset.card_erase_of_mem hmC, hcard]; omega
      have hih := ih C' hC'_card hCer_conn
      obtain ⟨y, hyC'⟩ := hCer_conn.nonempty
      have hyC : y ∈ C := Finset.mem_of_mem_erase hyC'
      have hym : y ≠ m := (Finset.mem_erase.mp hyC').1
      have hreach := ((isConnected_iff C).mp hC).2 m hmC y hyC
      have hex_nbr : ∃ d₀ : Dir, d₀.step m ∈ C' := by
        cases hreach using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd rfl hym
        | @head _ b hstep _ =>
          obtain ⟨d₀, hd₀⟩ := (adjacent_iff_exists_dir m b).mp hstep.2.2
          refine ⟨d₀, Finset.mem_erase.mpr ⟨Dir.step_ne_self d₀ m, hd₀ ▸ hstep.2.1⟩⟩
      obtain ⟨d₀, hwC'⟩ := hex_nbr
      set w : Cell := d₀.step m
      set Fm := (boundaryFaces C).filter (fun f ↦ f.1 = m)
      set Fr := (boundaryFaces C).filter (fun f ↦ f.1 ≠ m)
      have hsplit : (boundaryFaces C).card = Fm.card + Fr.card := by
        simpa [Fm, Fr] using
          (Finset.card_filter_add_card_filter_not (s := boundaryFaces C)
            (p := fun f : Cell × Dir ↦ f.1 = m)).symm
      have hFm_sub : Fm ⊆ (allDirFinset.erase d₀).image (fun d ↦ (m, d)) := by
        intro f hf
        simp only [Fm, Finset.mem_filter, mem_boundaryFaces] at hf
        rcases f with ⟨a, d⟩
        dsimp only at hf
        rcases hf with ⟨⟨_, hdnot⟩, rfl⟩
        refine Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨?_, mem_allDirFinset d⟩, rfl⟩
        rintro rfl
        exact hdnot (Finset.mem_of_mem_erase hwC')
      have hFm_card : Fm.card ≤ 5 := by
        calc Fm.card ≤ ((allDirFinset.erase d₀).image (fun d ↦ (m, d))).card :=
              Finset.card_le_card hFm_sub
          _ ≤ (allDirFinset.erase d₀).card := Finset.card_image_le
          _ = 5 := by rw [Finset.card_erase_of_mem (mem_allDirFinset d₀), card_allDirFinset]
      have hwface_mem : (w, d₀.neg) ∈ boundaryFaces C' := by
        rw [mem_boundaryFaces]
        refine ⟨hwC', ?_⟩
        simp only [w, Dir.step_neg_step]
        exact Finset.notMem_erase m C
      have hFr_sub : Fr ⊆ (boundaryFaces C').erase (w, d₀.neg) := by
        intro f hf
        simp only [Fr, Finset.mem_filter, mem_boundaryFaces] at hf
        rcases hf with ⟨⟨hf1, hf2⟩, hne⟩
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro heq
          have : f.2.step f.1 = m := by
            rw [heq]; simp [w]
          exact hf2 (this ▸ hmC)
        · rw [mem_boundaryFaces]
          exact ⟨Finset.mem_erase.mpr ⟨hne, hf1⟩, fun h ↦ hf2 (Finset.mem_of_mem_erase h)⟩
      have hFr_card : Fr.card ≤ (boundaryFaces C').card - 1 := by
        calc Fr.card ≤ ((boundaryFaces C').erase (w, d₀.neg)).card := Finset.card_le_card hFr_sub
          _ = (boundaryFaces C').card - 1 := Finset.card_erase_of_mem hwface_mem
      have hpos_bf : 1 ≤ (boundaryFaces C').card := Finset.card_pos.mpr ⟨(w, d₀.neg), hwface_mem⟩
      omega

/-- One step across edge `v` (`f.2.Perp v`) of boundary face `f = (a, d)` of `D`:
concave corner (0 moves), flat slide (1 slide), or convex edge (1 convex transition). -/
def faceStep (D : Config) (f : Cell × Dir) (v : Dir) : Cell × Dir :=
  if v.step (f.2.step f.1) ∈ D then (v.step (f.2.step f.1), v.neg)
  else if v.step f.1 ∈ D then (v.step f.1, f.2)
  else (f.1, v)

/-- Stepping from a boundary face across an edge lands on a boundary face. -/
theorem faceStep_mem_boundaryFaces {D : Config} {f : Cell × Dir} {v : Dir}
    (hf : f ∈ boundaryFaces D) :
    faceStep D f v ∈ boundaryFaces D := by
  rw [mem_boundaryFaces] at hf ⊢
  simp only [faceStep]
  split_ifs with h1 h2
  · simp only [Dir.step_neg_step]; exact ⟨h1, hf.2⟩
  · exact ⟨h2, by rwa [Dir.step_comm]⟩
  · exact ⟨hf.1, h2⟩

/-- Adjacency in the symmetric 4-regular boundary face graph of `D`. -/
def FaceAdj (D : Config) (f₁ f₂ : Cell × Dir) : Prop :=
  f₁ ∈ boundaryFaces D ∧ f₂ ∈ boundaryFaces D ∧
    ∃ v : Dir, f₁.2.Perp v ∧ f₂ = faceStep D f₁ v

/-- `FaceAdj D` is symmetric. -/
theorem FaceAdj.symm {D : Config} {f₁ f₂ : Cell × Dir} (h : FaceAdj D f₁ f₂) :
    FaceAdj D f₂ f₁ := by
  rcases h with ⟨hf₁, hf₂, v, hperp, rfl⟩
  refine ⟨hf₂, hf₁, ?_⟩
  rcases f₁ with ⟨a, d⟩
  rw [mem_boundaryFaces] at hf₁
  dsimp only at hf₁ hperp ⊢
  simp only [faceStep]
  by_cases h1 : v.step (d.step a) ∈ D
  · simp only [h1, ↓reduceIte]
    refine ⟨d.neg, hperp.symm.neg_left.neg_right, ?_⟩
    simp [hf₁.1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.step a ∈ D
    · simp only [h2, ↓reduceIte]
      refine ⟨v.neg, hperp.neg_right, ?_⟩
      have hback1 : v.neg.step (d.step (v.step a)) = d.step a := by
        rw [Dir.step_comm, Dir.step_neg_step]
      have hback2 : v.neg.step (v.step a) = a := by simp
      simp [hback1, hback2, hf₁.1, hf₁.2]
    · simp only [h2, ↓reduceIte]
      refine ⟨d, hperp.symm, ?_⟩
      have hback1 : d.step (v.step a) = v.step (d.step a) := Dir.step_comm d v a
      simp [hback1, h1, hf₁.2]

/-- Adjacent boundary faces touch empty cells in the same connected component of `ℤ³ \ D`. -/
theorem FaceAdj.sameEmptyComp {D : Config} {f₁ f₂ : Cell × Dir} (h : FaceAdj D f₁ f₂) :
    SameEmptyComp D (f₁.2.step f₁.1) (f₂.2.step f₂.1) := by
  rcases h with ⟨hf₁, hf₂, v, _, rfl⟩
  rw [mem_boundaryFaces] at hf₁
  rcases f₁ with ⟨a, d⟩
  dsimp only at hf₁ ⊢
  simp only [faceStep]
  by_cases h1 : v.step (d.step a) ∈ D
  · simp only [h1, ↓reduceIte, Dir.step_neg_step]
    exact SameEmptyComp.refl hf₁.2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.step a ∈ D
    · simp only [h2, ↓reduceIte]
      have hcomm : d.step (v.step a) = v.step (d.step a) := Dir.step_comm d v a
      rw [hcomm]
      exact SameEmptyComp.of_adj hf₁.2 h1 (adjacent_step v (d.step a))
    · simp only [h2, ↓reduceIte]
      have hs1 := SameEmptyComp.of_adj hf₁.2 h1 (adjacent_step v (d.step a))
      have hs2 := SameEmptyComp.of_adj h1 h2 (by
        rw [Dir.step_comm]; exact (adjacent_step d (v.step a)).symm)
      exact hs1.trans hs2

/-- Each `FaceAdj D` step on a connected backbone `D` corresponds to either `0` moves (concave
corner) or `1` valid sliding-cube move (slide or convex transition). -/
theorem FaceAdj.validMove_or_eq {D : Config} (hD : IsConnected D) {f₁ f₂ : Cell × Dir}
    (h : FaceAdj D f₁ f₂) :
    f₁.2.step f₁.1 = f₂.2.step f₂.1 ∨
      ValidMove (insert (f₁.2.step f₁.1) D) (insert (f₂.2.step f₂.1) D) := by
  rcases h with ⟨hf₁, _, v, hperp, rfl⟩
  rw [mem_boundaryFaces] at hf₁
  rcases f₁ with ⟨a, d⟩
  dsimp only at hf₁ hperp ⊢
  set e : Cell := d.step a
  have her : (insert e D).erase e = D := Finset.erase_insert hf₁.2
  simp only [faceStep]
  by_cases h1 : v.step (d.step a) ∈ D
  · simp only [h1, ↓reduceIte, Dir.step_neg_step]; exact Or.inl rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v.step a ∈ D
    · simp only [h2, ↓reduceIte]
      right
      have hcomm : d.step (v.step a) = v.step e := Dir.step_comm d v a
      rw [hcomm]
      have hslide : IsSlide (insert e D) e (v.step e) := by
        rw [isSlide_iff_dir]
        refine ⟨Finset.mem_insert_self e D, ?_, by rwa [her], v, d.neg,
          hperp.symm.neg_right, rfl, ?_, ?_⟩
        · intro hm
          rcases Finset.mem_insert.mp hm with heq | hmD
          · exact Dir.step_ne_self v e heq
          · exact h1 hmD
        · simp only [e, Dir.step_neg_step]; exact Finset.mem_insert_of_mem hf₁.1
        · simp only [e, Dir.step_neg_step]; exact Finset.mem_insert_of_mem h2
      have hmv := ValidMove.of_slide hslide
      rwa [her] at hmv
    · simp only [h2, ↓reduceIte]
      right
      have hconv : IsConvexTransition (insert e D) e (v.step a) := by
        rw [isConvexTransition_iff_dir]
        refine ⟨Finset.mem_insert_self e D, ?_, by rwa [her], d.neg, v,
          hperp.neg_left, ?_, ?_, ?_⟩
        · intro hm
          rcases Finset.mem_insert.mp hm with heq | hmD
          · have : d.neg.step (v.step e) = e := by
              rw [Dir.step_comm]
              simpa [e, Dir.step_neg_step] using heq
            exact Dir.step_perp_ne_self hperp.neg_left e this
          · exact h2 hmD
        · simp only [e, Dir.step_neg_step]; exact Finset.mem_insert_of_mem hf₁.1
        · intro hm
          rcases Finset.mem_insert.mp hm with heq | hmD
          · exact Dir.step_ne_self v e heq
          · exact h1 hmD
        · simp only [e]; rw [Dir.step_comm d.neg v, Dir.step_neg_step]
      have hmv := ValidMove.of_convexTransition hconv
      rwa [her] at hmv

/-! ### Discrete $\mathbb{Z}/2$ Ray-Parity Separation -/

/-- Whether the unit face separating `p` and `w.step p` appears in `S` (with either orientation). -/
private def faceIn (S : Finset (Cell × Dir)) (p : Cell) (w : Dir) : Bool :=
  decide ((p, w) ∈ S ∨ (w.step p, w.neg) ∈ S)

private theorem faceIn_symm (S : Finset (Cell × Dir)) (p : Cell) (w : Dir) :
    faceIn S (w.step p) w.neg = faceIn S p w := by
  simp only [faceIn, Dir.step_neg_step, Dir.neg_neg]
  by_cases h1 : (p, w) ∈ S <;> by_cases h2 : (w.step p, w.neg) ∈ S <;> simp [h1, h2]

private theorem faceIn_of_mem_left {S : Finset (Cell × Dir)}
    {p : Cell} {w : Dir} (h : (p, w) ∈ S) :
    faceIn S p w = true := by
  simp [faceIn, h]

private theorem faceIn_false_of_both_mem {D : Config} {S : Finset (Cell × Dir)}
    (hS : S ⊆ boundaryFaces D) {p : Cell} {w : Dir} (hp : p ∈ D) (hwp : w.step p ∈ D) :
    faceIn S p w = false := by
  simp only [faceIn, decide_eq_false_iff_not, not_or]
  refine ⟨fun h ↦ ((mem_boundaryFaces D _).mp (hS h)).2 hwp,
    fun h ↦ ((mem_boundaryFaces D _).mp (hS h)).2 (by simpa using hp)⟩

private theorem faceIn_false_of_both_notMem {D : Config} {S : Finset (Cell × Dir)}
    (hS : S ⊆ boundaryFaces D) {p : Cell} {w : Dir} (hp : p ∉ D) (hwp : w.step p ∉ D) :
    faceIn S p w = false := by
  simp only [faceIn, decide_eq_false_iff_not, not_or]
  refine ⟨fun h ↦ hp ((mem_boundaryFaces D _).mp (hS h)).1,
    fun h ↦ hwp ((mem_boundaryFaces D _).mp (hS h)).1⟩

private theorem mem_iff_of_faceAdj_closed {D : Config} {S : Finset (Cell × Dir)}
    (hclosed : ∀ f ∈ S, ∀ g, FaceAdj D f g → g ∈ S) {f g : Cell × Dir} (h : FaceAdj D f g) :
    f ∈ S ↔ g ∈ S :=
  ⟨fun hf ↦ hclosed f hf g h, fun hg ↦ hclosed g hg f h.symm⟩

private theorem faceIn_eq_decide_left {D : Config} {S : Finset (Cell × Dir)}
    (hS : S ⊆ boundaryFaces D) {p : Cell} {w : Dir} (hwp : w.step p ∉ D) :
    faceIn S p w = decide ((p, w) ∈ S) := by
  have h2 : (w.step p, w.neg) ∉ S := fun h ↦ hwp ((mem_boundaryFaces D _).mp (hS h)).1
  simp [faceIn, h2]

private theorem faceIn_eq_decide_right {D : Config} {S : Finset (Cell × Dir)}
    (hS : S ⊆ boundaryFaces D) {p : Cell} {w : Dir} (hp : p ∉ D) :
    faceIn S p w = decide ((w.step p, w.neg) ∈ S) := by
  have h1 : (p, w) ∉ S := fun h ↦ hp ((mem_boundaryFaces D _).mp (hS h)).1
  simp [faceIn, h1]

/-- The $\mathbb{Z}/2$ XOR of a face indicator `F` around the lattice edge determined by cell `p`
and two perpendicular directions `d₁, d₂`. -/
private def edgeXorDir (F : Cell → Dir → Bool) (p : Cell) (d₁ d₂ : Dir) : Bool :=
  Bool.xor (Bool.xor (F p d₁) (F (d₂.step p) d₁)) (Bool.xor (F p d₂) (F (d₁.step p) d₂))

private theorem edgeXorDir_symm (F : Cell → Dir → Bool) (p : Cell) (d₁ d₂ : Dir) :
    edgeXorDir F p d₁ d₂ = edgeXorDir F p d₂ d₁ := by
  simp only [edgeXorDir]
  cases F p d₁ <;> cases F (d₂.step p) d₁ <;> cases F p d₂ <;> cases F (d₁.step p) d₂ <;> rfl

private theorem edgeXorDir_flip_left {F : Cell → Dir → Bool}
    (hsym : ∀ p w, F (w.step p) w.neg = F p w) (q : Cell) (d₁ d₂ : Dir) :
    edgeXorDir F (d₁.neg.step q) d₁ d₂ = edgeXorDir F q d₁.neg d₂ := by
  simp only [edgeXorDir]
  have hstep_inv : ∀ c : Cell, d₁.step (d₁.neg.step c) = c := fun c ↦ by
    simpa [Dir.neg_neg] using Dir.step_neg_step d₁.neg c
  have h1 : F (d₁.neg.step q) d₁ = F q d₁.neg := by
    have := hsym (d₁.neg.step q) d₁; rw [hstep_inv] at this; exact this.symm
  have h2 : F (d₂.step (d₁.neg.step q)) d₁ = F (d₂.step q) d₁.neg := by
    rw [Dir.step_comm d₂ d₁.neg q]
    have := hsym (d₁.neg.step (d₂.step q)) d₁; rw [hstep_inv] at this; exact this.symm
  rw [h1, h2, hstep_inv]
  cases F q d₁.neg <;> cases F (d₂.step q) d₁.neg <;>
    cases F (d₁.neg.step q) d₂ <;> cases F q d₂ <;> rfl

private theorem edgeXorDir_flip_right {F : Cell → Dir → Bool}
    (hsym : ∀ p w, F (w.step p) w.neg = F p w) (q : Cell) (d₁ d₂ : Dir) :
    edgeXorDir F (d₂.neg.step q) d₁ d₂ = edgeXorDir F q d₁ d₂.neg := by
  rw [edgeXorDir_symm, edgeXorDir_flip_left hsym, edgeXorDir_symm]

private theorem edgeXorDir_xor (F₁ F₂ : Cell → Dir → Bool) (p : Cell) (d₁ d₂ : Dir) :
    edgeXorDir (fun c w ↦ Bool.xor (F₁ c w) (F₂ c w)) p d₁ d₂ =
      Bool.xor (edgeXorDir F₁ p d₁ d₂) (edgeXorDir F₂ p d₁ d₂) := by
  simp only [edgeXorDir]
  have hbool : ∀ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : Bool,
      Bool.xor (Bool.xor (Bool.xor a₁ a₂) (Bool.xor b₁ b₂))
        (Bool.xor (Bool.xor c₁ c₂) (Bool.xor e₁ e₂)) =
      Bool.xor (Bool.xor (Bool.xor a₁ b₁) (Bool.xor c₁ e₁))
        (Bool.xor (Bool.xor a₂ b₂) (Bool.xor c₂ e₂)) := by decide
  exact hbool _ _ _ _ _ _ _ _

/-- For any 2×2×2 block `{q + ax·dx + ay·dy + az·dz}`, the $\mathbb{Z}/2$ XOR of `edgeXorDir F`
over its 6 internal lattice edges is identically `false`. -/
private theorem six_edges_xor_false (F : Cell → Dir → Bool) (q : Cell) (dx dy dz : Dir) :
    Bool.xor
      (Bool.xor
        (Bool.xor (edgeXorDir F q dx dy) (edgeXorDir F q dx dz))
        (edgeXorDir F q dy dz))
      (Bool.xor
        (Bool.xor (edgeXorDir F (dz.step q) dx dy) (edgeXorDir F (dy.step q) dx dz))
        (edgeXorDir F (dx.step q) dy dz)) = false := by
  simp only [edgeXorDir]
  have hxy : dy.step (dx.step q) = dx.step (dy.step q) := Dir.step_comm dy dx q
  have hxz : dz.step (dx.step q) = dx.step (dz.step q) := Dir.step_comm dz dx q
  have hyz : dz.step (dy.step q) = dy.step (dz.step q) := Dir.step_comm dz dy q
  rw [hxy, hxz, hyz]
  have hbool : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : Bool,
      Bool.xor
        (Bool.xor
          (Bool.xor (Bool.xor (Bool.xor a₁ a₂) (Bool.xor b₁ b₂))
            (Bool.xor (Bool.xor a₁ a₃) (Bool.xor c₁ c₂)))
          (Bool.xor (Bool.xor b₁ b₃) (Bool.xor c₁ c₃)))
        (Bool.xor
          (Bool.xor (Bool.xor (Bool.xor a₃ a₄) (Bool.xor b₃ b₄))
            (Bool.xor (Bool.xor a₂ a₄) (Bool.xor c₃ c₄)))
          (Bool.xor (Bool.xor b₂ b₄) (Bool.xor c₂ c₄))) = false := by decide
  exact hbool _ _ _ _ _ _ _ _ _ _ _ _

private def xBound (S : Finset (Cell × Dir)) : ℤ :=
  ((S.sum (fun f ↦ f.1.1.natAbs) : ℕ) : ℤ) + 2

private theorem xBound_gt (S : Finset (Cell × Dir)) {f : Cell × Dir} (hf : f ∈ S) :
    f.1.1 + 1 < xBound S := by
  have hle : f.1.1.natAbs ≤ S.sum (fun g ↦ g.1.1.natAbs) :=
    Finset.single_le_sum (f := fun g : Cell × Dir ↦ g.1.1.natAbs) (fun _ _ ↦ Nat.zero_le _) hf
  have hle_z : (f.1.1.natAbs : ℤ) ≤ ((S.sum (fun g ↦ g.1.1.natAbs) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hle
  have habs : f.1.1 ≤ (f.1.1.natAbs : ℤ) := Int.le_natAbs
  simp only [xBound]
  omega

private theorem faceIn_false_of_xBound {S : Finset (Cell × Dir)} {p : Cell} {w : Dir}
    (hp : xBound S ≤ p.1) : faceIn S p w = false := by
  simp only [faceIn, decide_eq_false_iff_not, not_or]
  constructor
  · intro h
    have hgt : p.1 + 1 < xBound S := xBound_gt S h
    omega
  · intro h
    have hgt : (w.step p).1 + 1 < xBound S := xBound_gt S h
    have hwx : p.1 - 1 ≤ (w.step p).1 := by
      cases w <;> simp only [Dir.step_posX, Dir.step_negX, Dir.step_posY, Dir.step_negY,
        Dir.step_posZ, Dir.step_negZ] <;> omega
    omega

private def genRayXor (F : Cell → Dir → Bool) (p : Cell) : ℕ → Bool
  | 0 => false
  | n + 1 => Bool.xor (F p .posX) (genRayXor F (Dir.posX.step p) n)

private theorem genRayXor_eq_false {F : Cell → Dir → Bool} {B : ℤ}
    (hvan : ∀ p w, B ≤ p.1 → F p w = false) :
    ∀ (n : ℕ) (p : Cell), B ≤ p.1 → genRayXor F p n = false
  | 0, _, _ => rfl
  | n + 1, p, hp => by
    simp only [genRayXor, hvan p .posX hp, Bool.false_xor]
    exact genRayXor_eq_false hvan n (Dir.posX.step p) (by simp; omega)

private theorem genRayXor_add_eq {F : Cell → Dir → Bool} {B : ℤ}
    (hvan : ∀ p w, B ≤ p.1 → F p w = false) :
    ∀ (n k : ℕ) (p : Cell), B ≤ p.1 + n → genRayXor F p (n + k) = genRayXor F p n
  | 0, k, p, hp => by simpa [genRayXor] using genRayXor_eq_false hvan k p (by omega)
  | n + 1, k, p, hp => by
    have hadd : n + 1 + k = (n + k) + 1 := by omega
    rw [hadd, genRayXor, genRayXor]
    congr 1
    exact genRayXor_add_eq hvan n k (Dir.posX.step p) (by simp; omega)

private theorem genRayXor_eq_of_bound {F : Cell → Dir → Bool} {B : ℤ}
    (hvan : ∀ p w, B ≤ p.1 → F p w = false) {p : Cell} {n m : ℕ}
    (hn : B ≤ p.1 + n) (hm : B ≤ p.1 + m) :
    genRayXor F p n = genRayXor F p m := by
  by_cases h : n ≤ m
  · have hadd := genRayXor_add_eq hvan n (m - n) p hn
    rw [Nat.add_sub_cancel' h] at hadd; exact hadd.symm
  · have h' : m ≤ n := by omega
    have hadd := genRayXor_add_eq hvan m (n - m) p hm
    rwa [Nat.add_sub_cancel' h'] at hadd

private theorem genRayXor_step_perp {F : Cell → Dir → Bool}
    (hedge : ∀ p w, Dir.posX.Perp w → edgeXorDir F p .posX w = false)
    {w : Dir} (hperp : Dir.posX.Perp w) :
    ∀ (n : ℕ) (p : Cell),
      Bool.xor (genRayXor F p n) (genRayXor F (w.step p) n) =
        Bool.xor (F p w) (F (p.1 + n, p.2.1, p.2.2) w)
  | 0, p => by simp [genRayXor]
  | n + 1, p => by
    simp only [genRayXor]
    have hcomm : w.step (Dir.posX.step p) = Dir.posX.step (w.step p) := Dir.step_comm w .posX p
    have hih := genRayXor_step_perp hedge hperp n (Dir.posX.step p)
    rw [hcomm] at hih
    have hpos : ((Dir.posX.step p).1 + (n : ℤ), (Dir.posX.step p).2.1, (Dir.posX.step p).2.2) =
        (p.1 + ((n + 1 : ℕ) : ℤ), p.2.1, p.2.2) := by
      simp only [Dir.step_posX, Prod.mk.injEq, and_true]; omega
    rw [hpos] at hih
    have he := hedge p w hperp
    simp only [edgeXorDir] at he
    have hbool : ∀ a b c d e f g : Bool,
        Bool.xor (Bool.xor a b) (Bool.xor c d) = false →
        Bool.xor e f = Bool.xor d g →
        Bool.xor (Bool.xor a e) (Bool.xor b f) = Bool.xor c g := by decide
    exact hbool _ _ _ _ _ _ _ he hih

/-- Any symmetric, finitely supported face indicator `F : Cell → Dir → Bool` with zero
$\mathbb{Z}/2$ boundary on all `posX`-incident lattice edges admits a global parity potential
`P : Cell → Bool` that flips across `(p, w)` iff `F p w = true`. -/
private theorem exists_parity_of_edge_xor {F : Cell → Dir → Bool} {B : ℤ}
    (hsym : ∀ p w, F (w.step p) w.neg = F p w)
    (hvan : ∀ p w, B ≤ p.1 → F p w = false)
    (hedge : ∀ p w, Dir.posX.Perp w → edgeXorDir F p .posX w = false) :
    ∃ P : Cell → Bool, ∀ p w, P (w.step p) = Bool.xor (P p) (F p w) := by
  let P : Cell → Bool := fun p ↦ genRayXor F p (B - p.1).toNat
  have hposX : ∀ p : Cell, P (Dir.posX.step p) = Bool.xor (P p) (F p .posX) := by
    intro p
    set m : ℕ := (B - p.1).toNat
    have hp1 : P p = genRayXor F p (m + 1) :=
      genRayXor_eq_of_bound hvan (by omega) (by omega)
    have hp2 : P (Dir.posX.step p) = genRayXor F (Dir.posX.step p) m :=
      genRayXor_eq_of_bound hvan (by omega) (by simp; omega)
    rw [hp1, hp2, genRayXor]
    cases F p .posX <;> cases genRayXor F (Dir.posX.step p) m <;> rfl
  refine ⟨P, fun p w ↦ ?_⟩
  by_cases hpx : w = .posX
  · subst hpx; exact hposX p
  · by_cases hnx : w = .negX
    · subst hnx
      have hpos := hposX (Dir.negX.step p)
      rw [show Dir.posX.step (Dir.negX.step p) = p by simp] at hpos
      have hs : F (Dir.negX.step p) .posX = F p .negX := by simpa using hsym p .negX
      rw [hs] at hpos
      revert hpos
      cases P (Dir.negX.step p) <;> cases P p <;> cases F p .negX <;> decide
    · have hperp : Dir.posX.Perp w := by cases w <;> simp_all [Dir.perp_iff]
      have hwx : (w.step p).1 = p.1 := by cases w <;> simp at hpx hnx ⊢
      have hsame_n : (B - (w.step p).1).toNat = (B - p.1).toNat := by rw [hwx]
      have hstep := genRayXor_step_perp hedge hperp (B - p.1).toNat p
      have hfar : F (p.1 + ((B - p.1).toNat : ℤ), p.2.1, p.2.2) w = false :=
        hvan _ w (by dsimp only; omega)
      rw [hfar, Bool.xor_false] at hstep
      change genRayXor F (w.step p) (B - (w.step p).1).toNat =
        Bool.xor (genRayXor F p (B - p.1).toNat) (F p w)
      rw [hsame_n]
      revert hstep
      cases genRayXor F p (B - p.1).toNat <;>
        cases genRayXor F (w.step p) (B - p.1).toNat <;> cases F p w <;> decide

/-- General 16-case edge-parity vanishing for any `S ⊆ boundaryFaces D` around any lattice edge
`(p, d₁, d₂)` (`d₁.Perp d₂`) where `S` is locally closed under `FaceAdj D` steps staying inside
the 4-cell box `{p, d₁.step p, d₂.step p, d₂.step (d₁.step p)}`. -/
private theorem edgeXorDir_false_of_local_closed {D : Config} {S : Finset (Cell × Dir)}
    (hS : S ⊆ boundaryFaces D) (p : Cell) {d₁ d₂ : Dir} (hperp : d₁.Perp d₂)
    (hloc : ∀ (f : Cell × Dir) (v : Dir),
      f ∈ boundaryFaces D → f.2.Perp v →
      f.1 ∈ ({p, d₁.step p, d₂.step p, d₂.step (d₁.step p)} : Finset Cell) →
      f.2.step f.1 ∈ ({p, d₁.step p, d₂.step p, d₂.step (d₁.step p)} : Finset Cell) →
      (faceStep D f v).1 ∈ ({p, d₁.step p, d₂.step p, d₂.step (d₁.step p)} : Finset Cell) →
      (faceStep D f v).2.step (faceStep D f v).1 ∈
        ({p, d₁.step p, d₂.step p, d₂.step (d₁.step p)} : Finset Cell) →
      v.step (f.2.step f.1) ∈ ({p, d₁.step p, d₂.step p, d₂.step (d₁.step p)} : Finset Cell) →
      (f ∈ S ↔ faceStep D f v ∈ S)) :
    edgeXorDir (faceIn S) p d₁ d₂ = false := by
  set box : Finset Cell := {p, d₁.step p, d₂.step p, d₂.step (d₁.step p)}
  have hcomm : d₁.step (d₂.step p) = d₂.step (d₁.step p) := Dir.step_comm d₁ d₂ p
  have hA_in : p ∈ box := by simp [box]
  have hB_in : d₁.step p ∈ box := by simp [box]
  have hC_in : d₂.step p ∈ box := by simp [box]
  have hE_in : d₂.step (d₁.step p) ∈ box := by simp [box]
  have hE'_in : d₁.step (d₂.step p) ∈ box := hcomm ▸ hE_in
  have hpair : ∀ {a : Cell} {d v : Dir} {g : Cell × Dir},
      a ∈ D → d.step a ∉ D → d.Perp v → faceStep D (a, d) v = g →
      a ∈ box → d.step a ∈ box → g.1 ∈ box → g.2.step g.1 ∈ box →
      v.step (d.step a) ∈ box → ((a, d) ∈ S ↔ g ∈ S) := by
    intro a d v g ha hda hpv hg h1 h2 h3 h4 h5
    have hf : (a, d) ∈ boundaryFaces D := (mem_boundaryFaces D _).mpr ⟨ha, hda⟩
    have := hloc (a, d) v hf hpv h1 h2 (hg ▸ h3) (hg ▸ h4) h5
    rwa [hg] at this
  simp only [edgeXorDir]
  by_cases hA : p ∈ D <;> by_cases hB : d₁.step p ∈ D <;>
    by_cases hC : d₂.step p ∈ D <;> by_cases hE : d₂.step (d₁.step p) ∈ D
  · rw [faceIn_false_of_both_mem hS hA hB, faceIn_false_of_both_mem hS hC (hcomm.symm ▸ hE),
      faceIn_false_of_both_mem hS hA hC, faceIn_false_of_both_mem hS hB hE]; rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_false_of_both_mem hS hA hB, faceIn_eq_decide_left hS hE',
      faceIn_false_of_both_mem hS hA hC, faceIn_eq_decide_left hS hE]
    have hfs : faceStep D (d₂.step p, d₁) d₂.neg = (d₁.step p, d₂) := by
      simp only [faceStep, hcomm, Dir.step_neg_step, hB, ↓reduceIte, Dir.neg_neg]
    have heq := hpair hC hE' hperp.neg_right hfs hC_in hE'_in hB_in hE_in
      (by simp [hcomm, hB_in])
    simp only [heq]; cases decide ((d₁.step p, d₂) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_false_of_both_mem hS hA hB, faceIn_eq_decide_right hS hC,
      faceIn_eq_decide_left hS hC, faceIn_false_of_both_mem hS hB hE]
    have hfs : faceStep D (p, d₂) d₁ = (d₁.step (d₂.step p), d₁.neg) := by
      simp only [faceStep, hE', ↓reduceIte]
    have heq := hpair hA hC hperp.symm hfs hA_in hC_in hE'_in (by simp [hC_in]) hE'_in
    simp only [heq]; cases decide ((d₁.step (d₂.step p), d₁.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_false_of_both_mem hS hA hB, faceIn_false_of_both_notMem hS hC hE',
      faceIn_eq_decide_left hS hC, faceIn_eq_decide_left hS hE]
    have hfs : faceStep D (p, d₂) d₁ = (d₁.step p, d₂) := by
      simp only [faceStep, hE', hB, ↓reduceIte]
    have heq := hpair hA hC hperp.symm hfs hA_in hC_in hB_in hE_in hE'_in
    simp only [heq]; cases decide ((d₁.step p, d₂) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_eq_decide_left hS hB, faceIn_false_of_both_mem hS hC hE',
      faceIn_false_of_both_mem hS hA hC, faceIn_eq_decide_right hS hB]
    have hfs : faceStep D (p, d₁) d₂ = (d₂.step (d₁.step p), d₂.neg) := by
      simp only [faceStep, hE, ↓reduceIte]
    have heq := hpair hA hB hperp hfs hA_in hB_in hE_in (by simp [hB_in]) hE_in
    simp only [heq]; cases decide ((d₂.step (d₁.step p), d₂.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_eq_decide_left hS hB, faceIn_eq_decide_left hS hE',
      faceIn_false_of_both_mem hS hA hC, faceIn_false_of_both_notMem hS hB hE]
    have hfs : faceStep D (p, d₁) d₂ = (d₂.step p, d₁) := by
      simp only [faceStep, hE, hC, ↓reduceIte]
    have heq := hpair hA hB hperp hfs hA_in hB_in hC_in hE'_in hE_in
    simp only [heq]; cases decide ((d₂.step p, d₁) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_eq_decide_left hS hB, faceIn_eq_decide_right hS hC,
      faceIn_eq_decide_left hS hC, faceIn_eq_decide_right hS hB]
    have hfs1 : faceStep D (p, d₁) d₂ = (d₂.step (d₁.step p), d₂.neg) := by
      simp only [faceStep, hE, ↓reduceIte]
    have heq1 := hpair hA hB hperp hfs1 hA_in hB_in hE_in (by simp [hB_in]) hE_in
    have hfs2 : faceStep D (p, d₂) d₁ = (d₁.step (d₂.step p), d₁.neg) := by
      simp only [faceStep, hE', ↓reduceIte]
    have heq2 := hpair hA hC hperp.symm hfs2 hA_in hC_in hE'_in (by simp [hC_in]) hE'_in
    simp only [heq1, heq2]
    cases decide ((d₂.step (d₁.step p), d₂.neg) ∈ S) <;>
      cases decide ((d₁.step (d₂.step p), d₁.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_eq_decide_left hS hB, faceIn_false_of_both_notMem hS hC hE',
      faceIn_eq_decide_left hS hC, faceIn_false_of_both_notMem hS hB hE]
    have hfs : faceStep D (p, d₁) d₂ = (p, d₂) := by
      simp only [faceStep, hE, hC, ↓reduceIte]
    have heq := hpair hA hB hperp hfs hA_in hB_in hA_in hC_in hE_in
    simp only [heq]; cases decide ((p, d₂) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_eq_decide_right hS hA, faceIn_false_of_both_mem hS hC hE',
      faceIn_eq_decide_right hS hA, faceIn_false_of_both_mem hS hB hE]
    have hBA : d₁.neg.step (d₁.step p) ∉ D := by simpa using hA
    have hfs : faceStep D (d₁.step p, d₁.neg) d₂ = (d₂.step p, d₂.neg) := by
      simp only [faceStep, Dir.step_neg_step, hC, ↓reduceIte]
    have heq := hpair hB hBA hperp.neg_left hfs hB_in (by simp [hA_in]) hC_in (by simp [hA_in])
      (by simp [hC_in])
    simp only [heq]; cases decide ((d₂.step p, d₂.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_eq_decide_right hS hA, faceIn_eq_decide_left hS hE',
      faceIn_eq_decide_right hS hA, faceIn_eq_decide_left hS hE]
    have hBA : d₁.neg.step (d₁.step p) ∉ D := by simpa using hA
    have hfs1 : faceStep D (d₁.step p, d₁.neg) d₂ = (d₂.step p, d₂.neg) := by
      simp only [faceStep, Dir.step_neg_step, hC, ↓reduceIte]
    have heq1 := hpair hB hBA hperp.neg_left hfs1 hB_in (by simp [hA_in]) hC_in (by simp [hA_in])
      (by simp [hC_in])
    have hfs2 : faceStep D (d₂.step p, d₁) d₂.neg = (d₁.step p, d₂) := by
      simp only [faceStep, hcomm, Dir.step_neg_step, hB, ↓reduceIte, Dir.neg_neg]
    have heq2 := hpair hC hE' hperp.neg_right hfs2 hC_in hE'_in hB_in hE_in
      (by simp [hcomm, hB_in])
    simp only [heq1, heq2]
    cases decide ((d₂.step p, d₂.neg) ∈ S) <;> cases decide ((d₁.step p, d₂) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_eq_decide_right hS hA, faceIn_eq_decide_right hS hC,
      faceIn_false_of_both_notMem hS hA hC, faceIn_false_of_both_mem hS hB hE]
    have hBA : d₁.neg.step (d₁.step p) ∉ D := by simpa using hA
    have hfs : faceStep D (d₁.step p, d₁.neg) d₂ = (d₁.step (d₂.step p), d₁.neg) := by
      simp only [faceStep, Dir.step_neg_step, hC, hE, hcomm, ↓reduceIte]
    have heq := hpair hB hBA hperp.neg_left hfs hB_in (by simp [hA_in]) hE'_in (by simp [hC_in])
      (by simp [hC_in])
    simp only [heq]; cases decide ((d₁.step (d₂.step p), d₁.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_eq_decide_right hS hA, faceIn_false_of_both_notMem hS hC hE',
      faceIn_false_of_both_notMem hS hA hC, faceIn_eq_decide_left hS hE]
    have hBA : d₁.neg.step (d₁.step p) ∉ D := by simpa using hA
    have hfs : faceStep D (d₁.step p, d₁.neg) d₂ = (d₁.step p, d₂) := by
      simp only [faceStep, Dir.step_neg_step, hC, hE, ↓reduceIte]
    have heq := hpair hB hBA hperp.neg_left hfs hB_in (by simp [hA_in]) hB_in hE_in
      (by simp [hC_in])
    simp only [heq]; cases decide ((d₁.step p, d₂) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_false_of_both_notMem hS hA hB, faceIn_false_of_both_mem hS hC hE',
      faceIn_eq_decide_right hS hA, faceIn_eq_decide_right hS hB]
    have hCA : d₂.neg.step (d₂.step p) ∉ D := by simpa using hA
    have hfs : faceStep D (d₂.step p, d₂.neg) d₁ = (d₂.step (d₁.step p), d₂.neg) := by
      simp only [faceStep, Dir.step_neg_step, hB, hcomm, hE, ↓reduceIte]
    have heq := hpair hC hCA hperp.symm.neg_left hfs hC_in (by simp [hA_in]) hE_in
      (by simp [hB_in]) (by simp [hB_in])
    simp only [heq]; cases decide ((d₂.step (d₁.step p), d₂.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_false_of_both_notMem hS hA hB, faceIn_eq_decide_left hS hE',
      faceIn_eq_decide_right hS hA, faceIn_false_of_both_notMem hS hB hE]
    have hfs : faceStep D (d₂.step p, d₁) d₂.neg = (d₂.step p, d₂.neg) := by
      simp only [faceStep, hcomm, Dir.step_neg_step, hB, hA, ↓reduceIte]
    have heq := hpair hC hE' hperp.neg_right hfs hC_in hE'_in hC_in (by simp [hA_in])
      (by simp [hcomm, hB_in])
    simp only [heq]; cases decide ((d₂.step p, d₂.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∈ D := by rwa [hcomm]
    rw [faceIn_false_of_both_notMem hS hA hB, faceIn_eq_decide_right hS hC,
      faceIn_false_of_both_notMem hS hA hC, faceIn_eq_decide_right hS hB]
    have hEC : d₁.neg.step (d₁.step (d₂.step p)) ∉ D := by simpa using hC
    have hfs : faceStep D (d₁.step (d₂.step p), d₁.neg) d₂.neg = (d₂.step (d₁.step p), d₂.neg) := by
      have h1 : d₂.neg.step (d₁.neg.step (d₁.step (d₂.step p))) = p := by simp
      have h2 : d₂.neg.step (d₁.step (d₂.step p)) = d₁.step p := by
        rw [Dir.step_comm d₂.neg d₁, Dir.step_neg_step]
      simp only [faceStep]; rw [h1, h2]; simp only [hA, hB, ↓reduceIte, hcomm]
    have heq := hpair hE' hEC hperp.neg_left.neg_right hfs hE'_in (by simp [hC_in]) hE_in
      (by simp [hB_in]) (by simp [hA_in])
    simp only [heq]; cases decide ((d₂.step (d₁.step p), d₂.neg) ∈ S) <;> rfl
  · have hE' : d₁.step (d₂.step p) ∉ D := by rwa [hcomm]
    rw [faceIn_false_of_both_notMem hS hA hB, faceIn_false_of_both_notMem hS hC hE',
      faceIn_false_of_both_notMem hS hA hC, faceIn_false_of_both_notMem hS hB hE]; rfl

/-- **Discrete Ray-Parity Separation Theorem**: on any connected configuration `D`, any two
boundary faces bordering the same connected component of `ℤ³ \ D` lie in the same connected
component of `FaceAdj D`. -/
theorem faceAdj_connected_of_sameEmptyComp {D : Config} (hD : IsConnected D)
    {f₁ f₂ : Cell × Dir} (hf₁ : f₁ ∈ boundaryFaces D) (hf₂ : f₂ ∈ boundaryFaces D)
    (hsame : SameEmptyComp D (f₁.2.step f₁.1) (f₂.2.step f₂.1)) :
    Relation.ReflTransGen (FaceAdj D) f₁ f₂ := by
  classical
  let S : Finset (Cell × Dir) :=
    (boundaryFaces D).filter (fun g ↦ Relation.ReflTransGen (FaceAdj D) f₁ g)
  have hS_sub : S ⊆ boundaryFaces D := Finset.filter_subset _ _
  have hS_closed : ∀ f ∈ S, ∀ g, FaceAdj D f g → g ∈ S := by
    intro f hf g hfg
    simp only [S, Finset.mem_filter] at hf ⊢
    exact ⟨hfg.2.1, hf.2.tail hfg⟩
  have hf₁S : f₁ ∈ S := Finset.mem_filter.mpr ⟨hf₁, .refl⟩
  obtain ⟨P, hP⟩ := exists_parity_of_edge_xor (F := faceIn S) (B := xBound S)
    (fun p w ↦ faceIn_symm S p w)
    (fun _ _ hp ↦ faceIn_false_of_xBound hp)
    (fun p w hperp ↦ edgeXorDir_false_of_local_closed hS_sub p hperp (fun f v hf hpv _ _ _ _ _ ↦
      mem_iff_of_faceAdj_closed hS_closed ⟨hf, faceStep_mem_boundaryFaces hf, v, hpv, rfl⟩))
  have hconst_D : ∀ u ∈ D, ∀ v ∈ D, P u = P v := by
    intro u hu v hv
    have hrt := ((isConnected_iff D).mp hD).2 u hu v hv
    induction hrt with
    | refl => rfl
    | @tail x y _ hstep ih =>
      obtain ⟨w, rfl⟩ := (adjacent_iff_exists_dir x y).mp hstep.2.2
      rw [hP x w, faceIn_false_of_both_mem hS_sub hstep.1 hstep.2.1, Bool.xor_false]
      exact ih hstep.1
  have hconst_E : ∀ u v : Cell, Relation.ReflTransGen (EmptyAdj D) u v → P u = P v := by
    intro u v hrt
    induction hrt with
    | refl => rfl
    | @tail x y _ hstep ih =>
      obtain ⟨hxD, hyD, hadj⟩ := (emptyAdj_iff D x y).mp hstep
      obtain ⟨w, rfl⟩ := (adjacent_iff_exists_dir x y).mp hadj
      rw [hP x w, faceIn_false_of_both_notMem hS_sub hxD hyD, Bool.xor_false]
      exact ih
  have hflip₁ : P (f₁.2.step f₁.1) = Bool.xor (P f₁.1) true := by
    rw [hP f₁.1 f₁.2, faceIn_of_mem_left hf₁S]
  have hflip₂ : P (f₂.2.step f₂.1) = Bool.xor (P f₂.1) (faceIn S f₂.1 f₂.2) := hP f₂.1 f₂.2
  have hD_eq : P f₁.1 = P f₂.1 :=
    hconst_D f₁.1 ((mem_boundaryFaces D f₁).mp hf₁).1 f₂.1 ((mem_boundaryFaces D f₂).mp hf₂).1
  have hE_eq : P (f₁.2.step f₁.1) = P (f₂.2.step f₂.1) :=
    hconst_E _ _ ((sameEmptyComp_iff D _ _).mp hsame).2.2
  have hfi₂ : faceIn S f₂.1 f₂.2 = true := by
    rw [hD_eq] at hflip₁
    rw [hflip₁, hflip₂] at hE_eq
    revert hE_eq
    cases P f₂.1 <;> cases faceIn S f₂.1 f₂.2 <;> decide
  have hf₂S : f₂ ∈ S := by
    rw [faceIn_eq_decide_left hS_sub ((mem_boundaryFaces D f₂).mp hf₂).2,
      decide_eq_true_eq] at hfi₂
    exact hfi₂
  exact (Finset.mem_filter.mp hf₂S).2

/-- Shortcutting any `ReflTransGen R`-path produces a duplicate-free list chain. -/
private theorem exists_nodup_rel_path {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ L : List α, L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain R := by
  classical
  have hex : ∃ L : List α, L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain R := by
    induction h with
    | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton _⟩
    | @tail x y _ hxy ih =>
      obtain ⟨L, hhead, hlast, hch⟩ := ih
      refine ⟨L ++ [y], ?_, by simp, ?_⟩
      · cases L with
        | nil => simp at hhead
        | cons u us => simpa using hhead
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton y, ?_⟩
        intro u hu v hv
        simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hv
        subst hv
        have hux : u = x := Option.some.inj (hu.symm.trans hlast)
        subst hux
        exact hxy
  obtain ⟨L, hL⟩ := hex
  have hmin : ∃ n : ℕ, ∃ M : List α, M.length = n ∧
      M.head? = some a ∧ M.getLast? = some b ∧ M.IsChain R :=
    ⟨L.length, L, rfl, hL⟩
  obtain ⟨M, hMlen, hMhead, hMlast, hMch⟩ := Nat.find_spec hmin
  refine ⟨M, ?_, hMhead, hMlast, hMch⟩
  by_contra hnot_nd
  have hsplit : ∃ p q r : List α, ∃ x : α, M = p ++ x :: (q ++ x :: r) := by
    clear hMlen hMhead hMlast hMch
    induction M with
    | nil => exact absurd List.nodup_nil hnot_nd
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnot_nd
      by_cases hmem : hd ∈ tl
      · obtain ⟨q, r, rfl⟩ := List.append_of_mem hmem
        exact ⟨[], q, r, hd, rfl⟩
      · have htl : ¬ tl.Nodup := fun hnd ↦ hnot_nd ⟨hmem, hnd⟩
        obtain ⟨p, q, r, x, rfl⟩ := ih htl
        exact ⟨hd :: p, q, r, x, rfl⟩
  obtain ⟨p, q, r, x, hMeq⟩ := hsplit
  let M' : List α := p ++ x :: r
  have hM'_lt : M'.length < Nat.find hmin := by rw [← hMlen, hMeq]; simp [M']
  have hM'_head : M'.head? = some a := by
    cases p with
    | nil => simpa [M', hMeq] using hMhead
    | cons h t => simpa [M', hMeq] using hMhead
  have hM'_last : M'.getLast? = some b := by
    rw [hMeq] at hMlast
    have h1 : (p ++ x :: (q ++ x :: r)).getLast? = (x :: r).getLast? := by
      have : p ++ x :: (q ++ x :: r) = (p ++ x :: q) ++ (x :: r) := by simp
      rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x r)]
    have h2 : M'.getLast? = (x :: r).getLast? :=
      List.getLast?_append_of_ne_nil p (List.cons_ne_nil x r)
    rw [h2, ← h1, hMlast]
  have hM'_ch : M'.IsChain R := by
    rw [hMeq] at hMch
    rw [List.isChain_append] at hMch ⊢
    rcases hMch with ⟨hp_ch, hrest_ch, hlink⟩
    have hxr_ch : (x :: r).IsChain R := by
      have h1 : x :: (q ++ x :: r) = (x :: q) ++ (x :: r) := rfl
      rw [h1, List.isChain_append] at hrest_ch
      exact hrest_ch.2.1
    refine ⟨hp_ch, hxr_ch, fun u hu v hv ↦ hlink u hu v ?_⟩
    simpa using hv
  exact Nat.find_min hmin hM'_lt ⟨M', rfl, hM'_head, hM'_last, hM'_ch⟩

/-- Lifting any `FaceAdj D`-chain `M` to a valid single-module reconfiguration trace on connected
backbone `D` with at most `M.length - 1` moves. -/
private theorem lift_faceAdj_chain {D : Config} (hD : IsConnected D) :
    ∀ (M : List (Cell × Dir)) (a b : Cell × Dir),
      M.head? = some a → M.getLast? = some b → M.IsChain (FaceAdj D) →
      ∃ trace : List Config,
        IsValidTrace trace ∧
        trace.head? = some (insert (a.2.step a.1) D) ∧
        trace.getLast? = some (insert (b.2.step b.1) D) ∧
        traceMoves trace ≤ M.length - 1 ∧
        ∀ C ∈ trace, ∃ f ∈ M, C = insert (f.2.step f.1) D := by
  intro M
  induction M with
  | nil => intro _ _ hh; simp at hh
  | cons x xs ih =>
    intro a b hh hl hchM
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      refine ⟨[insert (a.2.step a.1) D], isValidTrace_singleton _, rfl, rfl, by simp, ?_⟩
      intro C hC
      exact ⟨a, List.mem_singleton_self a, List.mem_singleton.mp hC⟩
    | cons y ys =>
      rw [List.isChain_cons_cons] at hchM
      have hl' : (y :: ys).getLast? = some b := by simpa using hl
      obtain ⟨rest, hr_val, hr_head, hr_last, hr_moves, hr_mem⟩ := ih y b rfl hl' hchM.2
      rcases hchM.1.validMove_or_eq hD with heq | hmv
      · refine ⟨rest, hr_val, ?_, hr_last, ?_, ?_⟩
        · rwa [heq]
        · simp only [List.length_cons] at hr_moves ⊢; omega
        · intro C hC
          obtain ⟨f, hf, rfl⟩ := hr_mem C hC
          exact ⟨f, List.mem_cons_of_mem a hf, rfl⟩
      · cases rest with
        | nil => exact absurd rfl hr_val.nonempty
        | cons r rs =>
          simp only [List.head?_cons, Option.some.injEq] at hr_head
          subst hr_head
          refine ⟨insert (a.2.step a.1) D :: insert (y.2.step y.1) D :: rs,
            isValidTrace_cons_cons.mpr ⟨hmv, hr_val⟩, rfl, ?_, ?_, ?_⟩
          · simpa using hr_last
          · rw [traceMoves_cons_cons]
            simp only [List.length_cons] at hr_moves ⊢; omega
          · intro C hC
            rcases List.mem_cons.mp hC with rfl | hC'
            · exact ⟨a, List.mem_cons_self, rfl⟩
            · obtain ⟨f, hf, rfl⟩ := hr_mem C hC'
              exact ⟨f, List.mem_cons_of_mem a hf, rfl⟩

/-- Lifting any `FaceAdj D`-path inside a closed face set `S` to a valid single-module
reconfiguration trace on connected backbone `D` with at most `S.card` moves. -/
theorem trace_of_faceAdj_closed {D : Config} (hD : IsConnected D)
    {S : Finset (Cell × Dir)}
    (hclosed : ∀ f ∈ S, ∀ g, FaceAdj D f g → g ∈ S)
    {f₁ f₂ : Cell × Dir} (hf₁ : f₁ ∈ S) (hreach : Relation.ReflTransGen (FaceAdj D) f₁ f₂) :
    ∃ trace : List Config,
      IsValidTrace trace ∧
      trace.head? = some (insert (f₁.2.step f₁.1) D) ∧
      trace.getLast? = some (insert (f₂.2.step f₂.1) D) ∧
      traceMoves trace ≤ S.card ∧
      ∀ C ∈ trace, ∃ f ∈ S, C = insert (f.2.step f.1) D := by
  obtain ⟨L, hnd, hhead, hlast, hch⟩ := exists_nodup_rel_path hreach
  have hL_sub : ∀ f ∈ L, f ∈ S := by
    have hgen : ∀ (M : List (Cell × Dir)) (g : Cell × Dir),
        M.head? = some g → g ∈ S → M.IsChain (FaceAdj D) → ∀ f ∈ M, f ∈ S := by
      intro M
      induction M with
      | nil => intro _ hh; simp at hh
      | cons a as ih =>
        intro g hg hgS hchM f hf
        simp only [List.head?_cons, Option.some.injEq] at hg
        subst hg
        rcases List.mem_cons.mp hf with rfl | hfas
        · exact hgS
        · cases as with
          | nil => simp at hfas
          | cons b bs =>
            rw [List.isChain_cons_cons] at hchM
            exact ih b rfl (hclosed a hgS b hchM.1) hchM.2 f hfas
    exact hgen L f₁ hhead hf₁ hch
  obtain ⟨trace, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ :=
    lift_faceAdj_chain hD L f₁ f₂ hhead hlast hch
  have hL_len : L.length ≤ S.card := by
    have hsub : L.toFinset ⊆ S := fun f hf ↦ hL_sub f (List.mem_toFinset.mp hf)
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := Finset.card_le_card hsub
  refine ⟨trace, ht_val, ht_head, ht_last, by omega, fun C hC ↦ ?_⟩
  obtain ⟨f, hfL, rfl⟩ := ht_mem C hC
  exact ⟨f, hL_sub f hfL, rfl⟩

/-- Given a `Nodup` `FaceAdj D`-chain `L` starting at a face with empty cell `m₀` and ending at
`f₂`, taking the suffix from the last visit to empty cell `m₀` yields a valid trace from
`insert m₀ D` to `insert (f₂.2.step f₂.1) D` whose intermediate steps (after the start) all lie in
faces with empty cell distinct from `m₀`. -/
theorem trace_of_faceAdj_from_cell {D : Config} (hD : IsConnected D)
    {m₀ : Cell} {S_avail : Finset (Cell × Dir)}
    {f₁ f₂ : Cell × Dir} (hf₁ : f₁ ∈ boundaryFaces D) (hf₂ : f₂ ∈ boundaryFaces D)
    (hm₀ : f₁.2.step f₁.1 = m₀) (hsame : SameEmptyComp D m₀ (f₂.2.step f₂.1))
    (hsub : ∀ f ∈ boundaryFaces D, SameEmptyComp D m₀ (f.2.step f.1) →
      f.2.step f.1 ≠ m₀ → f ∈ S_avail) :
    ∃ trace : List Config,
      IsValidTrace trace ∧
      trace.head? = some (insert m₀ D) ∧
      trace.getLast? = some (insert (f₂.2.step f₂.1) D) ∧
      traceMoves trace ≤ S_avail.card ∧
      ∀ C ∈ trace, C = insert m₀ D ∨ ∃ f ∈ S_avail, C = insert (f.2.step f.1) D := by
  have hreach := faceAdj_connected_of_sameEmptyComp hD hf₁ hf₂ (hm₀.symm ▸ hsame)
  obtain ⟨L, hnd, hhead, hlast, hch⟩ := exists_nodup_rel_path hreach
  -- Extract the suffix starting at the last element of `L` whose empty cell equals `m₀`.
  have hsuffix : ∀ (M : List (Cell × Dir)),
      M.Nodup → M.getLast? = some f₂ → M.IsChain (FaceAdj D) →
      (∃ g ∈ M, g.2.step g.1 = m₀) →
      ∃ (hd : Cell × Dir) (tl : List (Cell × Dir)),
        (hd :: tl).Nodup ∧ hd.2.step hd.1 = m₀ ∧ (hd :: tl).getLast? = some f₂ ∧
        (hd :: tl).IsChain (FaceAdj D) ∧ (∀ f ∈ hd :: tl, f ∈ M) ∧
        ∀ f ∈ tl, f.2.step f.1 ≠ m₀ := by
    intro M
    induction M with
    | nil => intro _ _ _ ⟨_, h, _⟩; simp at h
    | cons x xs ih =>
      intro hMnd hMlast hMch hex
      by_cases hxs : ∃ g ∈ xs, g.2.step g.1 = m₀
      · have hxs_ne : xs ≠ [] := by rintro rfl; rcases hxs with ⟨_, h, _⟩; simp at h
        have hxs_last : xs.getLast? = some f₂ := by
          rw [List.getLast?_cons_of_ne_nil hxs_ne] at hMlast; exact hMlast
        have hxs_ch : xs.IsChain (FaceAdj D) := by
          cases xs with
          | nil => exact absurd rfl hxs_ne
          | cons y ys => exact (List.isChain_cons_cons.mp hMch).2
        obtain ⟨hd, tl, hnd', hhd, hlast', hch', hmem', hne'⟩ :=
          ih (List.nodup_cons.mp hMnd).2 hxs_last hxs_ch hxs
        exact ⟨hd, tl, hnd', hhd, hlast', hch',
          fun f hf ↦ List.mem_cons_of_mem x (hmem' f hf), hne'⟩
      · have hx_eq : x.2.step x.1 = m₀ := by
          rcases hex with ⟨g, hg, hgm⟩
          rcases List.mem_cons.mp hg with rfl | hgxs
          · exact hgm
          · exact absurd ⟨g, hgxs, hgm⟩ hxs
        exact ⟨x, xs, hMnd, hx_eq, hMlast, hMch, fun _ hf ↦ hf,
          fun f hf hfm ↦ hxs ⟨f, hf, hfm⟩⟩
  have hL_same : ∀ f ∈ L, f ∈ boundaryFaces D ∧ SameEmptyComp D m₀ (f.2.step f.1) := by
    have hgen : ∀ (M : List (Cell × Dir)) (g : Cell × Dir),
        M.head? = some g → g ∈ boundaryFaces D → SameEmptyComp D m₀ (g.2.step g.1) →
        M.IsChain (FaceAdj D) →
        ∀ f ∈ M, f ∈ boundaryFaces D ∧ SameEmptyComp D m₀ (f.2.step f.1) := by
      intro M
      induction M with
      | nil => intro _ hh; simp at hh
      | cons a as ih =>
        intro g hg hgbf hgs hchM f hf
        simp only [List.head?_cons, Option.some.injEq] at hg
        subst hg
        rcases List.mem_cons.mp hf with rfl | hfas
        · exact ⟨hgbf, hgs⟩
        · cases as with
          | nil => simp at hfas
          | cons b bs =>
            rw [List.isChain_cons_cons] at hchM
            exact ih b rfl hchM.1.2.1 (hgs.trans hchM.1.sameEmptyComp) hchM.2 f hfas
    exact hgen L f₁ hhead hf₁ (hm₀ ▸ SameEmptyComp.refl ((mem_boundaryFaces D f₁).mp hf₁).2) hch
  have hex_m0 : ∃ g ∈ L, g.2.step g.1 = m₀ := by
    cases L with
    | nil => simp at hhead
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨x, List.mem_cons_self, hhead ▸ hm₀⟩
  obtain ⟨hd, tl, hnd', hhd, hlast', hch', hmem', hne'⟩ := hsuffix L hnd hlast hch hex_m0
  obtain ⟨trace, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ :=
    lift_faceAdj_chain hD (hd :: tl) hd f₂ rfl hlast' hch'
  rw [hhd] at ht_head
  have htl_sub : ∀ f ∈ tl, f ∈ S_avail := by
    intro f hf
    have hfs := hL_same f (hmem' f (List.mem_cons_of_mem hd hf))
    exact hsub f hfs.1 hfs.2 (hne' f hf)
  have htl_len : tl.length ≤ S_avail.card := by
    have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd').2
    have hsub_fs : tl.toFinset ⊆ S_avail := fun f hf ↦ htl_sub f (List.mem_toFinset.mp hf)
    calc tl.length = tl.toFinset.card := (List.toFinset_card_of_nodup htl_nd).symm
      _ ≤ S_avail.card := Finset.card_le_card hsub_fs
  simp only [List.length_cons, Nat.add_sub_cancel] at ht_moves
  refine ⟨trace, ht_val, ht_head, ht_last, le_trans ht_moves htl_len, fun C hC ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := ht_mem C hC
  rcases List.mem_cons.mp hf with rfl | hftl
  · exact Or.inl (by rw [hhd])
  · exact Or.inr ⟨f, htl_sub f hftl, rfl⟩

/-- Restriction of `FaceAdj D` to a subset `T` of faces. -/
def FaceAdjOn (D : Config) (T : Finset (Cell × Dir)) (f g : Cell × Dir) : Prop :=
  f ∈ T ∧ g ∈ T ∧ FaceAdj D f g

/-- `FaceAdjOn D T` is symmetric. -/
theorem FaceAdjOn.symm {D : Config} {T : Finset (Cell × Dir)} {f g : Cell × Dir}
    (h : FaceAdjOn D T f g) : FaceAdjOn D T g f :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Lifting a `FaceAdjOn D T`-path to a valid single-module reconfiguration trace on connected
backbone `D` staying strictly within faces of `T` and using at most `T.card - 1` moves. -/
theorem trace_of_faceAdjOn {D : Config} (hD : IsConnected D)
    {T : Finset (Cell × Dir)} {f₁ f₂ : Cell × Dir} (hf₁ : f₁ ∈ T)
    (hreach : Relation.ReflTransGen (FaceAdjOn D T) f₁ f₂) :
    ∃ trace : List Config,
      IsValidTrace trace ∧
      trace.head? = some (insert (f₁.2.step f₁.1) D) ∧
      trace.getLast? = some (insert (f₂.2.step f₂.1) D) ∧
      traceMoves trace ≤ T.card - 1 ∧
      ∀ C ∈ trace, ∃ f ∈ T, C = insert (f.2.step f.1) D := by
  obtain ⟨L, hnd, hhead, hlast, hch⟩ := exists_nodup_rel_path hreach
  have hch_adj : L.IsChain (FaceAdj D) := hch.imp (fun _ _ h ↦ h.2.2)
  have hL_sub : ∀ f ∈ L, f ∈ T := by
    have hgen : ∀ (M : List (Cell × Dir)) (g : Cell × Dir),
        M.head? = some g → g ∈ T → M.IsChain (FaceAdjOn D T) → ∀ f ∈ M, f ∈ T := by
      intro M
      induction M with
      | nil => intro _ hh; simp at hh
      | cons a as ih =>
        intro g hg hgT hchM f hf
        simp only [List.head?_cons, Option.some.injEq] at hg
        subst hg
        rcases List.mem_cons.mp hf with rfl | hfas
        · exact hgT
        · cases as with
          | nil => simp at hfas
          | cons b bs =>
            rw [List.isChain_cons_cons] at hchM
            exact ih b rfl hchM.1.2.1 hchM.2 f hfas
    exact hgen L f₁ hhead hf₁ hch
  obtain ⟨trace, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ :=
    lift_faceAdj_chain hD L f₁ f₂ hhead hlast hch_adj
  have hL_len : L.length ≤ T.card := by
    have hsub : L.toFinset ⊆ T := fun f hf ↦ hL_sub f (List.mem_toFinset.mp hf)
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ T.card := Finset.card_le_card hsub
  refine ⟨trace, ht_val, ht_head, ht_last, by omega, fun C hC ↦ ?_⟩
  obtain ⟨f, hfL, rfl⟩ := ht_mem C hC
  exact ⟨f, hL_sub f hfL, rfl⟩

/-- Indicator of the subset of the 6 faces of cube `u` selected by `b : Dir → Bool`. -/
private def cubeFace (u : Cell) (b : Dir → Bool) (p : Cell) (w : Dir) : Bool :=
  if p = u then b w else if w.step p = u then b w.neg else false

private theorem cubeFace_symm (u : Cell) (b : Dir → Bool) (p : Cell) (w : Dir) :
    cubeFace u b (w.step p) w.neg = cubeFace u b p w := by
  simp only [cubeFace, Dir.step_neg_step, Dir.neg_neg]
  by_cases h1 : w.step p = u
  · have h2 : p ≠ u := fun h ↦ Dir.step_ne_self w u (h ▸ h1)
    simp [h1, h2]
  · by_cases h2 : p = u
    · subst h2
      have hne : w.step p ≠ p := Dir.step_ne_self w p
      simp [hne]
    · simp [h1, h2]

private theorem cubeFace_eq_false_of_ne {u : Cell} {b : Dir → Bool} {p : Cell} {w : Dir}
    (h1 : p ≠ u) (h2 : w.step p ≠ u) : cubeFace u b p w = false := by
  simp [cubeFace, h1, h2]

private theorem edgeXorDir_cubeFace_at (u : Cell) (b : Dir → Bool) {d₁ d₂ : Dir}
    (hperp : d₁.Perp d₂) :
    edgeXorDir (cubeFace u b) u d₁ d₂ = Bool.xor (b d₁) (b d₂) := by
  have h1 : d₁.step u ≠ u := Dir.step_ne_self d₁ u
  have h2 : d₂.step u ≠ u := Dir.step_ne_self d₂ u
  have h3 : d₁.step (d₂.step u) ≠ u := Dir.step_perp_ne_self hperp u
  have h4 : d₂.step (d₁.step u) ≠ u := Dir.step_perp_ne_self hperp.symm u
  simp only [edgeXorDir, cubeFace, ↓reduceIte, h1, h2, h3, h4]
  cases b d₁ <;> cases b d₂ <;> rfl

private theorem edgeXorDir_cubeFace_of_avoid (u : Cell) (b : Dir → Bool) (p : Cell)
    {d₁ d₂ : Dir} (hne1 : u ≠ p) (hne2 : u ≠ d₁.step p) (hne3 : u ≠ d₂.step p)
    (hne4 : u ≠ d₂.step (d₁.step p)) :
    edgeXorDir (cubeFace u b) p d₁ d₂ = false := by
  have hcomm : d₁.step (d₂.step p) = d₂.step (d₁.step p) := Dir.step_comm d₁ d₂ p
  simp only [edgeXorDir,
    cubeFace_eq_false_of_ne (Ne.symm hne1) (Ne.symm hne2),
    cubeFace_eq_false_of_ne (Ne.symm hne3) (hcomm ▸ Ne.symm hne4),
    cubeFace_eq_false_of_ne (Ne.symm hne1) (Ne.symm hne3),
    cubeFace_eq_false_of_ne (Ne.symm hne2) (Ne.symm hne4)]
  rfl

/-- Stepping along two directions perpendicular to `dz` from `dz.step u` never returns to `u`. -/
private theorem step_perp_ne_of_shift (u : Cell) {dx dy dz : Dir}
    (hxz : dx.Perp dz) (hyz : dy.Perp dz) :
    u ≠ dz.step u ∧ u ≠ dx.step (dz.step u) ∧ u ≠ dy.step (dz.step u) ∧
      u ≠ dy.step (dx.step (dz.step u)) := by
  rcases u with ⟨x, y, z⟩
  cases dz <;> cases dx <;> cases dy <;> simp_all [Dir.perp_iff] <;> omega

/-- **Punctured Surface Connectivity Theorem**: on a connected configuration `C` with a
nonarticulate module `u ∈ C` (`D = C.erase u` connected) and any empty component `H` of `ℤ³ \ C`,
removing the faces of `u` leaves `S_H \ faces(u)` connected under `FaceAdj D` restricted to
`S_H \ faces(u)`. -/
theorem faceAdj_connected_punctured {C : Config} {u e₀ : Cell}
    (hu_na : IsNonarticulate C u)
    {T : Finset (Cell × Dir)}
    (hT : ∀ f, f ∈ T ↔ f ∈ boundaryFaces C ∧ SameEmptyComp C e₀ (f.2.step f.1) ∧ f.1 ≠ u)
    {f₁ f₂ : Cell × Dir} (hf₁ : f₁ ∈ T) (hf₂ : f₂ ∈ T) :
    Relation.ReflTransGen (FaceAdjOn (C.erase u) T) f₁ f₂ := by
  classical
  set D := C.erase u
  have hD : IsConnected D := ((isNonarticulate_iff C u).mp hu_na).2
  have hT_sub_D : T ⊆ boundaryFaces D := by
    intro f hf
    obtain ⟨hf_bf, _, hf_ne⟩ := (hT f).mp hf
    rw [mem_boundaryFaces] at hf_bf ⊢
    exact ⟨Finset.mem_erase.mpr ⟨hf_ne, hf_bf.1⟩, fun h ↦ hf_bf.2 (Finset.mem_of_mem_erase h)⟩
  let S₁ : Finset (Cell × Dir) :=
    T.filter (fun g ↦ Relation.ReflTransGen (FaceAdjOn D T) f₁ g)
  have hS₁_sub_T : S₁ ⊆ T := Finset.filter_subset _ _
  have hS₁_sub_D : S₁ ⊆ boundaryFaces D := hS₁_sub_T.trans hT_sub_D
  have hf₁S₁ : f₁ ∈ S₁ := Finset.mem_filter.mpr ⟨hf₁, .refl⟩
  -- Around any edge whose 4 incident cells avoid `u`, `S₁` has zero edge-XOR.
  have hedge_S₁ : ∀ (p : Cell) (d₁ d₂ : Dir), d₁.Perp d₂ →
      u ≠ p → u ≠ d₁.step p → u ≠ d₂.step p → u ≠ d₂.step (d₁.step p) →
      edgeXorDir (faceIn S₁) p d₁ d₂ = false := by
    intro p d₁ d₂ hperp hne1 hne2 hne3 hne4
    apply edgeXorDir_false_of_local_closed hS₁_sub_D p hperp
    intro f v hfD hpv hf1 hf2 hg1 hg2 hcn
    set g := faceStep D f v
    have hnotu : ∀ c ∈ ({p, d₁.step p, d₂.step p, d₂.step (d₁.step p)} : Finset Cell), c ≠ u := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
    have hfg : FaceAdj D f g := ⟨hfD, faceStep_mem_boundaryFaces hfD, v, hpv, rfl⟩
    have hf1_ne : f.1 ≠ u := hnotu f.1 hf1
    have hf2_ne : f.2.step f.1 ≠ u := hnotu (f.2.step f.1) hf2
    have hg1_ne : g.1 ≠ u := hnotu g.1 hg1
    have hg2_ne : g.2.step g.1 ≠ u := hnotu (g.2.step g.1) hg2
    have hcn_ne : v.step (f.2.step f.1) ≠ u := hnotu (v.step (f.2.step f.1)) hcn
    have hsame_C : SameEmptyComp C (f.2.step f.1) (g.2.step g.1) := by
      have hf_notC : f.2.step f.1 ∉ C :=
        fun h ↦ ((mem_boundaryFaces D f).mp hfD).2 (Finset.mem_erase.mpr ⟨hf2_ne, h⟩)
      dsimp only [g, faceStep]
      split_ifs with h1 h2
      · simp only [Dir.step_neg_step]; exact SameEmptyComp.refl hf_notC
      · have hcomm : f.2.step (v.step f.1) = v.step (f.2.step f.1) := Dir.step_comm f.2 v f.1
        rw [hcomm]
        exact SameEmptyComp.of_adj hf_notC
          (fun h ↦ h1 (Finset.mem_erase.mpr ⟨hcn_ne, h⟩)) (adjacent_step v (f.2.step f.1))
      · have hc_notC : v.step (f.2.step f.1) ∉ C :=
          fun h ↦ h1 (Finset.mem_erase.mpr ⟨hcn_ne, h⟩)
        have hv_ne : v.step f.1 ≠ u := by simpa [g, faceStep, h1, h2] using hg2_ne
        have h2_notC : v.step f.1 ∉ C :=
          fun h ↦ h2 (Finset.mem_erase.mpr ⟨hv_ne, h⟩)
        exact (SameEmptyComp.of_adj hf_notC hc_notC (adjacent_step v (f.2.step f.1))).trans
          (SameEmptyComp.of_adj hc_notC h2_notC (by
            rw [Dir.step_comm]; exact (adjacent_step f.2 (v.step f.1)).symm))
    have hT_iff : f ∈ T ↔ g ∈ T := by
      have hgD : g ∈ boundaryFaces D := faceStep_mem_boundaryFaces (v := v) hfD
      have hf_bf : f ∈ boundaryFaces C := (mem_boundaryFaces C f).mpr
        ⟨Finset.mem_of_mem_erase ((mem_boundaryFaces D f).mp hfD).1,
          fun h ↦ ((mem_boundaryFaces D f).mp hfD).2 (Finset.mem_erase.mpr ⟨hf2_ne, h⟩)⟩
      have hg_bf : g ∈ boundaryFaces C := (mem_boundaryFaces C g).mpr
        ⟨Finset.mem_of_mem_erase ((mem_boundaryFaces D g).mp hgD).1,
          fun h ↦ ((mem_boundaryFaces D g).mp hgD).2 (Finset.mem_erase.mpr ⟨hg2_ne, h⟩)⟩
      simp only [hT, hf_bf, hg_bf, true_and]
      exact ⟨fun h ↦ ⟨h.1.trans hsame_C, hg1_ne⟩, fun h ↦ ⟨h.1.trans hsame_C.symm, hf1_ne⟩⟩
    constructor
    · intro hfS
      have hfT : f ∈ T := hS₁_sub_T hfS
      have hgT : g ∈ T := hT_iff.mp hfT
      exact Finset.mem_filter.mpr ⟨hgT, (Finset.mem_filter.mp hfS).2.tail ⟨hfT, hgT, hfg⟩⟩
    · intro hgS
      have hgT : g ∈ T := hS₁_sub_T hgS
      have hfT : f ∈ T := hT_iff.mpr hgT
      exact Finset.mem_filter.mpr ⟨hfT, (Finset.mem_filter.mp hgS).2.tail ⟨hgT, hfT, hfg.symm⟩⟩
  -- At every corner of cube `u`, the 3 incident edges of `u` have XOR `false`.
  let e : Dir → Dir → Bool := fun d₁ d₂ ↦ edgeXorDir (faceIn S₁) u d₁ d₂
  have hcorner : ∀ dx dy dz : Dir, dx.Perp dy → dx.Perp dz → dy.Perp dz →
      Bool.xor (Bool.xor (e dx dy) (e dx dz)) (e dy dz) = false := by
    intro dx dy dz hxy hxz hyz
    have h6 := six_edges_xor_false (faceIn S₁) u dx dy dz
    obtain ⟨hz1, hz2, hz3, hz4⟩ := step_perp_ne_of_shift u hxz hyz
    obtain ⟨hy1, hy2, hy3, hy4⟩ := step_perp_ne_of_shift u hxy hyz.symm
    obtain ⟨hx1, hx2, hx3, hx4⟩ := step_perp_ne_of_shift u hxy.symm hxz.symm
    have he1 : edgeXorDir (faceIn S₁) (dz.step u) dx dy = false :=
      hedge_S₁ (dz.step u) dx dy hxy hz1 hz2 hz3 hz4
    have he2 : edgeXorDir (faceIn S₁) (dy.step u) dx dz = false :=
      hedge_S₁ (dy.step u) dx dz hxz hy1 hy2 hy3 hy4
    have he3 : edgeXorDir (faceIn S₁) (dx.step u) dy dz = false :=
      hedge_S₁ (dx.step u) dy dz hyz hx1 hx2 hx3 hx4
    rw [he1, he2, he3] at h6
    simpa [e] using h6
  -- Explicit 6-face patch `b : Dir → Bool` on cube `u` cancelling all 12 edges of `u`.
  let b : Dir → Bool := fun d ↦
    match d with
    | .posX => false
    | .posY => e .posX .posY
    | .negY => e .posX .negY
    | .posZ => e .posX .posZ
    | .negZ => e .posX .negZ
    | .negX => Bool.xor (e .posX .posY) (e .negX .posY)
  have hb_posX : ∀ w : Dir, Dir.posX.Perp w → e .posX w = Bool.xor (b .posX) (b w) := by
    intro w hw
    cases w <;> simp_all [b, Dir.perp_iff]
  have hb_negX : ∀ w : Dir, Dir.negX.Perp w → e .negX w = Bool.xor (b .negX) (b w) := by
    intro w hw
    have hpx_py_pz := hcorner .posX .posY .posZ
      (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff])
    have hnx_py_pz := hcorner .negX .posY .posZ
      (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff])
    have hpx_py_nz := hcorner .posX .posY .negZ
      (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff])
    have hnx_py_nz := hcorner .negX .posY .negZ
      (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff])
    have hpx_ny_pz := hcorner .posX .negY .posZ
      (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff])
    have hnx_ny_pz := hcorner .negX .negY .posZ
      (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff]) (by simp [Dir.perp_iff])
    cases w with
    | posX | negX => simp [Dir.perp_iff] at hw
    | posY =>
      simp only [b]
      cases e .posX .posY <;> cases e .negX .posY <;> rfl
    | posZ =>
      simp only [b]
      revert hpx_py_pz hnx_py_pz
      cases e .posX .posY <;> cases e .posX .posZ <;> cases e .posY .posZ <;>
        cases e .negX .posY <;> cases e .negX .posZ <;> decide
    | negZ =>
      simp only [b]
      revert hpx_py_nz hnx_py_nz
      cases e .posX .posY <;> cases e .posX .negZ <;> cases e .posY .negZ <;>
        cases e .negX .posY <;> cases e .negX .negZ <;> decide
    | negY =>
      simp only [b]
      revert hpx_py_pz hnx_py_pz hpx_ny_pz hnx_ny_pz
      cases e .posX .posY <;> cases e .posX .posZ <;> cases e .posY .posZ <;>
        cases e .negX .posY <;> cases e .negX .posZ <;> cases e .posX .negY <;>
        cases e .negY .posZ <;> cases e .negX .negY <;> decide
  -- Define patched face indicator `F_mod = faceIn S₁ ⊕ cubeFace u b`.
  let F_mod : Cell → Dir → Bool := fun p w ↦ Bool.xor (faceIn S₁ p w) (cubeFace u b p w)
  have hF_symm : ∀ p w, F_mod (w.step p) w.neg = F_mod p w := by
    intro p w; simp only [F_mod, faceIn_symm, cubeFace_symm]
  let B : ℤ := max (xBound S₁) (u.1 + 2)
  have hF_van : ∀ p w, B ≤ p.1 → F_mod p w = false := by
    intro p w hp
    have h1 : xBound S₁ ≤ p.1 := le_trans (le_max_left _ _) hp
    have h2 : u.1 + 2 ≤ p.1 := le_trans (le_max_right _ _) hp
    have hne_p : p ≠ u := fun h ↦ by subst h; omega
    have hne_wp : w.step p ≠ u := by
      intro h
      have hwx : p.1 - 1 ≤ (w.step p).1 := by
        cases w <;> simp only [Dir.step_posX, Dir.step_negX, Dir.step_posY, Dir.step_negY,
          Dir.step_posZ, Dir.step_negZ] <;> omega
      rw [h] at hwx; omega
    simp only [F_mod, faceIn_false_of_xBound h1, cubeFace_eq_false_of_ne hne_p hne_wp]; rfl
  have hF_edge : ∀ p w, Dir.posX.Perp w → edgeXorDir F_mod p .posX w = false := by
    intro p w hperp
    rw [show F_mod = fun c d ↦ Bool.xor (faceIn S₁ c d) (cubeFace u b c d) from rfl,
      edgeXorDir_xor]
    suffices heq : edgeXorDir (faceIn S₁) p .posX w = edgeXorDir (cubeFace u b) p .posX w by
      rw [heq]; cases edgeXorDir (cubeFace u b) p .posX w <;> rfl
    by_cases h1 : u = p
    · subst h1
      rw [edgeXorDir_cubeFace_at u b hperp]
      exact hb_posX w hperp
    · by_cases h2 : u = Dir.posX.step p
      · have hp_eq : p = Dir.negX.step u := by rw [h2]; simp
        subst hp_eq
        have hfl1 := edgeXorDir_flip_left (faceIn_symm S₁) u .posX w
        have hfl2 := edgeXorDir_flip_left (cubeFace_symm u b) u .posX w
        simp only [Dir.neg_posX] at hfl1 hfl2
        rw [hfl1, hfl2, edgeXorDir_cubeFace_at u b (by simpa using hperp.neg_left)]
        exact hb_negX w (by simpa using hperp.neg_left)
      · by_cases h3 : u = w.step p
        · have hp_eq : p = w.neg.step u := by rw [h3]; simp
          subst hp_eq
          rw [edgeXorDir_flip_right (faceIn_symm S₁) u .posX w,
            edgeXorDir_flip_right (cubeFace_symm u b) u .posX w,
            edgeXorDir_cubeFace_at u b hperp.neg_right]
          exact hb_posX w.neg hperp.neg_right
        · by_cases h4 : u = w.step (Dir.posX.step p)
          · have hp_eq : p = w.neg.step (Dir.negX.step u) := by
              rw [h4, Dir.step_comm .negX w, Dir.step_neg_step]; simp
            subst hp_eq
            have hstep_eq : w.neg.step (Dir.negX.step u) = Dir.negX.step (w.neg.step u) :=
              Dir.step_comm w.neg .negX u
            rw [hstep_eq]
            have hfl1 := edgeXorDir_flip_left (faceIn_symm S₁) (w.neg.step u) .posX w
            have hfl2 := edgeXorDir_flip_left (cubeFace_symm u b) (w.neg.step u) .posX w
            simp only [Dir.neg_posX] at hfl1 hfl2
            rw [hfl1, hfl2, edgeXorDir_flip_right (faceIn_symm S₁) u .negX w,
              edgeXorDir_flip_right (cubeFace_symm u b) u .negX w,
              edgeXorDir_cubeFace_at u b (by simpa using hperp.neg_left.neg_right)]
            exact hb_negX w.neg (by simpa using hperp.neg_left.neg_right)
          · rw [hedge_S₁ p .posX w hperp h1 h2 h3 h4,
              edgeXorDir_cubeFace_of_avoid u b p h1 h2 h3 h4]
  -- Obtain the global parity potential `P` for `F_mod`.
  obtain ⟨P, hP⟩ := exists_parity_of_edge_xor hF_symm hF_van hF_edge
  have huC : u ∈ C := ((isNonarticulate_iff C u).mp hu_na).1
  -- `P` is constant on `D = C.erase u` (since `u ∉ D`).
  have hconst_D : ∀ x ∈ D, ∀ y ∈ D, P x = P y := by
    intro x hx y hy
    have hrt := ((isConnected_iff D).mp hD).2 x hx y hy
    induction hrt with
    | refl => rfl
    | @tail a c _ hstep ih =>
      obtain ⟨w, rfl⟩ := (adjacent_iff_exists_dir a c).mp hstep.2.2
      have ha_ne : a ≠ u := (Finset.mem_erase.mp hstep.1).1
      have hc_ne : w.step a ≠ u := (Finset.mem_erase.mp hstep.2.1).1
      rw [hP a w]
      simp only [F_mod, faceIn_false_of_both_mem hS₁_sub_D hstep.1 hstep.2.1,
        cubeFace_eq_false_of_ne ha_ne hc_ne, Bool.xor_false]
      exact ih hstep.1
  -- `P` is constant on the `C`-empty component `H` of `e₀` (since `u ∈ C`, so `u ∉ H`).
  have hconst_E : ∀ x y : Cell, Relation.ReflTransGen (EmptyAdj C) x y → P x = P y := by
    intro x y hrt
    induction hrt with
    | refl => rfl
    | @tail a c _ hstep ih =>
      obtain ⟨haC, hcC, hadj⟩ := (emptyAdj_iff C a c).mp hstep
      obtain ⟨w, rfl⟩ := (adjacent_iff_exists_dir a c).mp hadj
      have ha_ne : a ≠ u := fun h ↦ haC (h ▸ huC)
      have hc_ne : w.step a ≠ u := fun h ↦ hcC (h ▸ huC)
      have haD : a ∉ D := fun h ↦ haC (Finset.mem_of_mem_erase h)
      have hcD : w.step a ∉ D := fun h ↦ hcC (Finset.mem_of_mem_erase h)
      rw [hP a w]
      simp only [F_mod, faceIn_false_of_both_notMem hS₁_sub_D haD hcD,
        cubeFace_eq_false_of_ne ha_ne hc_ne, Bool.xor_false]
      exact ih
  -- Across `f₁ ∈ S₁`, `P` flips; across `f₂ ∈ T`, `P` flips iff `f₂ ∈ S₁`.
  have hf₁T := (hT f₁).mp hf₁
  have hf₂T := (hT f₂).mp hf₂
  have hf₁_e_ne : f₁.2.step f₁.1 ≠ u := fun h ↦ ((mem_boundaryFaces C f₁).mp hf₁T.1).2 (h ▸ huC)
  have hf₂_e_ne : f₂.2.step f₂.1 ≠ u := fun h ↦ ((mem_boundaryFaces C f₂).mp hf₂T.1).2 (h ▸ huC)
  have hflip₁ : P (f₁.2.step f₁.1) = Bool.xor (P f₁.1) true := by
    rw [hP f₁.1 f₁.2]
    simp only [F_mod, faceIn_of_mem_left hf₁S₁, cubeFace_eq_false_of_ne hf₁T.2.2 hf₁_e_ne,
      Bool.xor_false]
  have hflip₂ : P (f₂.2.step f₂.1) = Bool.xor (P f₂.1) (faceIn S₁ f₂.1 f₂.2) := by
    rw [hP f₂.1 f₂.2]
    simp only [F_mod, cubeFace_eq_false_of_ne hf₂T.2.2 hf₂_e_ne, Bool.xor_false]
  have hD_eq : P f₁.1 = P f₂.1 :=
    hconst_D f₁.1 ((mem_boundaryFaces D f₁).mp (hT_sub_D hf₁)).1
      f₂.1 ((mem_boundaryFaces D f₂).mp (hT_sub_D hf₂)).1
  have hE_eq : P (f₁.2.step f₁.1) = P (f₂.2.step f₂.1) :=
    hconst_E _ _ ((sameEmptyComp_iff C _ _).mp (hf₁T.2.1.symm.trans hf₂T.2.1)).2.2
  have hfi₂ : faceIn S₁ f₂.1 f₂.2 = true := by
    rw [hD_eq] at hflip₁
    rw [hflip₁, hflip₂] at hE_eq
    revert hE_eq
    cases P f₂.1 <;> cases faceIn S₁ f₂.1 f₂.2 <;> decide
  have hf₂S₁ : f₂ ∈ S₁ := by
    rw [faceIn_eq_decide_left hS₁_sub_D ((mem_boundaryFaces D f₂).mp (hT_sub_D hf₂)).2,
      decide_eq_true_eq] at hfi₂
    exact hfi₂
  exact (Finset.mem_filter.mp hf₂S₁).2

end Papers.arxiv_2507_04170
