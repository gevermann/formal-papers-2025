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

public import Papers.arxiv_2507_04170.SurfaceGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Obtaining Musketeer Modules via `LocateAndFree` (Lemma 2)

Formalizes **Lemma 2 (`lem:buildMusketeers`, `main.tex:298-313`)**:
for any connected 3D cube configuration `C` of `n` modules and any `k < n`, a sequence of `k`
peelable musketeer modules can be exposed on the outer boundary of `C` in at most
`4 * k * n + 2 * k` moves while keeping every intermediate configuration inside the bounding box
of `C` (`InPlaceTrace C C' 0 trace`) and leaving the outer boundary of `C` untouched.

The proof constructs `LocateAndFree` (`locateAndFree`) unconditionally from first principles using:
- the polycube surface-area bound `card_boundaryFaces_le` (`≤ 4n + 2`),
- the discrete $\mathbb{Z}/2$ ray-parity separation theorems (`faceAdj_connected_of_sameEmptyComp`
  and `faceAdj_connected_punctured`),
- the orthogonal-attachment uniqueness lemma for cavity-only cut components, and
- minimal-leaf induction over nested cavities with pairwise disjoint boundary face sets.

## Main definitions

- `IsPeelableMusketeers`: predicate asserting that a list of modules can be peeled one by one from
  the outer boundary while keeping the remaining configuration connected at each step.

## Main results

- `locateAndFree`: exposes one nonarticulate module on the outer boundary of any connected
  configuration `C` (`2 ≤ C.card`) in at most `4 * C.card + 2` moves, leaving `InUnboundedComp C`
  empty and all outer-boundary modules of `C` static.
- `lem_buildMusketeers`: **Lemma 2 (`lem:buildMusketeers`)** — exposes `k` peelable outer-boundary
  musketeers for any `k < C.card` in at most `4 * k * C.card + 2 * k` in-place moves.
- `lem_buildMusketeers_witness`: concrete non-vacuity witness on a 7-module configuration with
  `k = 6` musketeers.
-/

public section

namespace Papers.arxiv_2507_04170

/-! ### Unbounded Component, Bounding Box, and Outer Boundary Helpers -/

private theorem walk_empty_posX {C : Config} (P : Cell → Prop)
    (hP : ∀ c, P c → c ∉ C) (hstep : ∀ c, P c → P (Dir.posX.step c)) :
    ∀ (n : ℕ) (p : Cell), P p → SameEmptyComp C p (p.1 + n, p.2.1, p.2.2)
  | 0, p, hp => by simpa using SameEmptyComp.refl (hP p hp)
  | n + 1, p, hp => by
    have h1 := SameEmptyComp.of_adj (hP p hp) (hP _ (hstep p hp)) (adjacent_step .posX p)
    have h2 := walk_empty_posX P hP hstep n (Dir.posX.step p) (hstep p hp)
    have hpos : ((Dir.posX.step p).1 + (n : ℤ), (Dir.posX.step p).2.1, (Dir.posX.step p).2.2) =
        (p.1 + ((n + 1 : ℕ) : ℤ), p.2.1, p.2.2) := by
      simp only [Dir.step_posX, Prod.mk.injEq, and_true]; omega
    rw [hpos] at h2
    exact h1.trans h2

private theorem walk_empty_posY {C : Config} (P : Cell → Prop)
    (hP : ∀ c, P c → c ∉ C) (hstep : ∀ c, P c → P (Dir.posY.step c)) :
    ∀ (n : ℕ) (p : Cell), P p → SameEmptyComp C p (p.1, p.2.1 + n, p.2.2)
  | 0, p, hp => by simpa using SameEmptyComp.refl (hP p hp)
  | n + 1, p, hp => by
    have h1 := SameEmptyComp.of_adj (hP p hp) (hP _ (hstep p hp)) (adjacent_step .posY p)
    have h2 := walk_empty_posY P hP hstep n (Dir.posY.step p) (hstep p hp)
    have hpos : ((Dir.posY.step p).1, (Dir.posY.step p).2.1 + (n : ℤ), (Dir.posY.step p).2.2) =
        (p.1, p.2.1 + ((n + 1 : ℕ) : ℤ), p.2.2) := by
      simp only [Dir.step_posY, Prod.mk.injEq, true_and, and_true]; omega
    rw [hpos] at h2
    exact h1.trans h2

private def coordBound (C : Config) : ℤ :=
  ((C.sum l1Norm : ℕ) : ℤ) + 2

private theorem coordBound_gt {C : Config} {a : Cell} (ha : a ∈ C) :
    -coordBound C < a.1 ∧ a.1 < coordBound C ∧
    -coordBound C < a.2.1 ∧ a.2.1 < coordBound C ∧
    -coordBound C < a.2.2 ∧ a.2.2 < coordBound C := by
  have hle : l1Norm a ≤ C.sum l1Norm :=
    Finset.single_le_sum (f := l1Norm) (fun _ _ ↦ Nat.zero_le _) ha
  have hle_z : (l1Norm a : ℤ) ≤ ((C.sum l1Norm : ℕ) : ℤ) := Int.ofNat_le.mpr hle
  rw [l1Norm_eq_sum] at hle_z
  have hneg : ∀ k : ℤ, -k ≤ (k.natAbs : ℤ) := fun k ↦ by
    have := Int.le_natAbs (a := -k); rwa [Int.natAbs_neg] at this
  have hx1 : a.1 ≤ (a.1.natAbs : ℤ) := Int.le_natAbs
  have hx2 : -a.1 ≤ (a.1.natAbs : ℤ) := hneg a.1
  have hy1 : a.2.1 ≤ (a.2.1.natAbs : ℤ) := Int.le_natAbs
  have hy2 : -a.2.1 ≤ (a.2.1.natAbs : ℤ) := hneg a.2.1
  have hz1 : a.2.2 ≤ (a.2.2.natAbs : ℤ) := Int.le_natAbs
  have hz2 : -a.2.2 ≤ (a.2.2.natAbs : ℤ) := hneg a.2.2
  simp only [coordBound]
  omega

/-- If every cell of `InUnboundedComp C` remains empty in `C'`, then `InUnboundedComp C` is
contained in `InUnboundedComp C'`. -/
private theorem inUnboundedComp_transfer {C C' : Config}
    (hdisj : ∀ e, InUnboundedComp C e → e ∉ C') {e : Cell} (he : InUnboundedComp C e) :
    InUnboundedComp C' e := by
  set M : ℤ := max (coordBound C) (coordBound C')
  have hM_C : ∀ c ∈ C, c.1 < M := fun c hc ↦
    lt_of_lt_of_le (coordBound_gt hc).2.1 (le_max_left _ _)
  have hM_C' : ∀ c ∈ C', c.1 < M := fun c hc ↦
    lt_of_lt_of_le (coordBound_gt hc).2.1 (le_max_right _ _)
  have hM_out : InUnboundedComp C (M, 0, 0) := InUnboundedComp.of_gt_max_x hM_C
  obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff C _ _).mp (he.sameEmptyComp hM_out)
  have hlift : ∀ q, Relation.ReflTransGen (EmptyAdj C) e q →
      Relation.ReflTransGen (EmptyAdj C') e q := by
    intro q hq
    induction hq with
    | refl => exact .refl
    | @tail r s hrs hs_step ih' =>
      obtain ⟨hrC, hsC, hadj⟩ := (emptyAdj_iff C r s).mp hs_step
      have hrOut : InUnboundedComp C r :=
        he.of_sameEmptyComp ((sameEmptyComp_iff C _ _).mpr ⟨he.notMem, hrC, hrs⟩)
      have hsOut : InUnboundedComp C s :=
        hrOut.of_sameEmptyComp (SameEmptyComp.of_adj hrC hsC hadj)
      exact ih'.tail ((emptyAdj_iff C' r s).mpr ⟨hdisj r hrOut, hdisj s hsOut, hadj⟩)
  exact (inUnboundedComp_iff C' e).mpr ⟨(M, 0, 0), hM_C',
    (sameEmptyComp_iff C' _ _).mpr ⟨hdisj e he, hdisj _ hM_out, hlift _ hrt⟩⟩

/-- Any cell strictly outside the axis-aligned bounding box of `C` lies in `InUnboundedComp C`. -/
theorem inUnboundedComp_of_not_inBBox {C : Config} {c : Cell}
    (hnot : ¬ InBBox C c) : InUnboundedComp C c := by
  rw [inBBox_iff] at hnot
  set M : ℤ := max (coordBound C) (max c.1 c.2.1 + 1)
  have hM_x : ∀ a ∈ C, a.1 < M := fun a ha ↦
    lt_of_lt_of_le (coordBound_gt ha).2.1 (le_max_left _ _)
  have hM_y : ∀ a ∈ C, a.2.1 < M := fun a ha ↦
    lt_of_lt_of_le (coordBound_gt ha).2.2.2.1 (le_max_left _ _)
  have hwalk_x : ∀ (q : Cell) (P : Cell → Prop),
      P q → (∀ x, P x → x ∉ C) → (∀ x, P x → P (Dir.posX.step x)) →
      InUnboundedComp C q := by
    intro q P hPq hPnot hPstep
    by_cases hqM : M ≤ q.1
    · exact InUnboundedComp.of_gt_max_x (fun a ha ↦ lt_of_lt_of_le (hM_x a ha) hqM)
    · have h1 := walk_empty_posX P hPnot hPstep (M - q.1).toNat q hPq
      have heq : q.1 + ((M - q.1).toNat : ℤ) = M := by omega
      rw [heq] at h1
      exact (InUnboundedComp.of_gt_max_x (fun a ha ↦ hM_x a ha)).of_sameEmptyComp h1.symm
  by_cases h1 : ∀ a ∈ C, c.1 < a.1
  · have hqM : c.2.1 < M := lt_of_lt_of_le (by omega) (le_max_right _ _)
    have hy := walk_empty_posY (C := C) (fun x ↦ x.1 = c.1)
      (fun x hx hmem ↦ by have := h1 x hmem; omega)
      (fun x hx ↦ by simpa using hx) (M - c.2.1).toNat c rfl
    have heqy : c.2.1 + ((M - c.2.1).toNat : ℤ) = M := by omega
    rw [heqy] at hy
    have h2 : InUnboundedComp C (c.1, M, c.2.2) :=
      hwalk_x (c.1, M, c.2.2) (fun x ↦ x.2.1 = M) rfl
        (fun x hx hmem ↦ by have := hM_y x hmem; omega)
        (fun x hx ↦ by simpa using hx)
    exact h2.of_sameEmptyComp hy.symm
  · by_cases h2 : ∀ a ∈ C, a.1 < c.1
    · exact InUnboundedComp.of_gt_max_x h2
    · by_cases h3 : ∀ a ∈ C, c.2.1 < a.2.1
      · exact hwalk_x c (fun x ↦ x.2.1 = c.2.1) rfl
          (fun x hx hmem ↦ by have := h3 x hmem; omega)
          (fun x hx ↦ by simpa using hx)
      · by_cases h4 : ∀ a ∈ C, a.2.1 < c.2.1
        · exact hwalk_x c (fun x ↦ x.2.1 = c.2.1) rfl
            (fun x hx hmem ↦ by have := h4 x hmem; omega)
            (fun x hx ↦ by simpa using hx)
        · by_cases h5 : ∀ a ∈ C, c.2.2 < a.2.2
          · exact hwalk_x c (fun x ↦ x.2.2 = c.2.2) rfl
              (fun x hx hmem ↦ by have := h5 x hmem; omega)
              (fun x hx ↦ by simpa using hx)
          · by_cases h6 : ∀ a ∈ C, a.2.2 < c.2.2
            · exact hwalk_x c (fun x ↦ x.2.2 = c.2.2) rfl
                (fun x hx hmem ↦ by have := h6 x hmem; omega)
                (fun x hx ↦ by simpa using hx)
            · push Not at h1 h2 h3 h4 h5 h6
              exact absurd ⟨h1, h2, h3, h4, h5, h6⟩ hnot

/-- Every configuration of at least `2` modules has at least two distinct modules on its outer
boundary. -/
theorem exists_two_outerBoundary_of_two_le {C : Config} (hcard : 2 ≤ C.card) :
    ∃ u v : Cell, u ≠ v ∧ IsOuterBoundary C u ∧ IsOuterBoundary C v := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₁, hu₁, hmin_x⟩ := Finset.exists_min_image C (fun c ↦ c.1) hne
  obtain ⟨u₂, hu₂, hmax_x⟩ := Finset.exists_max_image C (fun c ↦ c.1) hne
  have hout_min_x : IsOuterBoundary C u₁ := (isOuterBoundary_iff C u₁).mpr
    ⟨hu₁, Dir.negX.step u₁, adjacent_step .negX u₁, inUnboundedComp_of_not_inBBox (by
      rw [inBBox_iff]; rintro ⟨⟨a, ha, hle⟩, _⟩; have := hmin_x a ha; simp at hle; omega)⟩
  have hout_max_x : IsOuterBoundary C u₂ := (isOuterBoundary_iff C u₂).mpr
    ⟨hu₂, Dir.posX.step u₂, adjacent_step .posX u₂, inUnboundedComp_of_not_inBBox (by
      rw [inBBox_iff]; rintro ⟨_, ⟨a, ha, hle⟩, _⟩; have := hmax_x a ha; simp at hle; omega)⟩
  by_cases hx : u₁ ≠ u₂
  · exact ⟨u₁, u₂, hx, hout_min_x, hout_max_x⟩
  push Not at hx
  obtain ⟨v₁, hv₁, hmin_y⟩ := Finset.exists_min_image C (fun c ↦ c.2.1) hne
  obtain ⟨v₂, hv₂, hmax_y⟩ := Finset.exists_max_image C (fun c ↦ c.2.1) hne
  have hout_min_y : IsOuterBoundary C v₁ := (isOuterBoundary_iff C v₁).mpr
    ⟨hv₁, Dir.negY.step v₁, adjacent_step .negY v₁, inUnboundedComp_of_not_inBBox (by
      rw [inBBox_iff]; rintro ⟨_, _, ⟨a, ha, hle⟩, _⟩; have := hmin_y a ha; simp at hle; omega)⟩
  have hout_max_y : IsOuterBoundary C v₂ := (isOuterBoundary_iff C v₂).mpr
    ⟨hv₂, Dir.posY.step v₂, adjacent_step .posY v₂, inUnboundedComp_of_not_inBBox (by
      rw [inBBox_iff]; rintro ⟨_, _, _, ⟨a, ha, hle⟩, _⟩; have := hmax_y a ha; simp at hle; omega)⟩
  by_cases hy : v₁ ≠ v₂
  · exact ⟨v₁, v₂, hy, hout_min_y, hout_max_y⟩
  push Not at hy
  obtain ⟨w₁, hw₁, hmin_z⟩ := Finset.exists_min_image C (fun c ↦ c.2.2) hne
  obtain ⟨w₂, hw₂, hmax_z⟩ := Finset.exists_max_image C (fun c ↦ c.2.2) hne
  have hout_min_z : IsOuterBoundary C w₁ := (isOuterBoundary_iff C w₁).mpr
    ⟨hw₁, Dir.negZ.step w₁, adjacent_step .negZ w₁, inUnboundedComp_of_not_inBBox (by
      rw [inBBox_iff]; rintro ⟨_, _, _, _, ⟨a, ha, hle⟩, _⟩
      have := hmin_z a ha; simp at hle; omega)⟩
  have hout_max_z : IsOuterBoundary C w₂ := (isOuterBoundary_iff C w₂).mpr
    ⟨hw₂, Dir.posZ.step w₂, adjacent_step .posZ w₂, inUnboundedComp_of_not_inBBox (by
      rw [inBBox_iff]; rintro ⟨_, _, _, _, _, ⟨a, ha, hle⟩⟩
      have := hmax_z a ha; simp at hle; omega)⟩
  by_cases hz : w₁ ≠ w₂
  · exact ⟨w₁, w₂, hz, hout_min_z, hout_max_z⟩
  push Not at hz
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hax : a.1 = u₁.1 := le_antisymm (hx ▸ hmax_x a ha) (hmin_x a ha)
  have hbx : b.1 = u₁.1 := le_antisymm (hx ▸ hmax_x b hb) (hmin_x b hb)
  have hay : a.2.1 = v₁.2.1 := le_antisymm (hy ▸ hmax_y a ha) (hmin_y a ha)
  have hby : b.2.1 = v₁.2.1 := le_antisymm (hy ▸ hmax_y b hb) (hmin_y b hb)
  have haz : a.2.2 = w₁.2.2 := le_antisymm (hz ▸ hmax_z a ha) (hmin_z a ha)
  have hbz : b.2.2 = w₁.2.2 := le_antisymm (hz ▸ hmax_z b hb) (hmin_z b hb)
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  dsimp only at hax hbx hay hby haz hbz
  exact absurd (by simp [hax, hbx, hay, hby, haz, hbz]) hab

/-! ### Connected Components and Minimal-Leaf Cut Decomposition -/

/-- Reachability inside configuration `C`. -/
private def ReachIn (C : Config) (x y : Cell) : Prop :=
  Relation.ReflTransGen (fun a b ↦ a ∈ C ∧ b ∈ C ∧ Adjacent a b) x y

private theorem ReachIn.symm {C : Config} {x y : Cell} (h : ReachIn C x y) : ReachIn C y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private theorem rtg_mono {r s : Cell → Cell → Prop} (h : ∀ a b, r a b → s a b) {a b : Cell}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen s a b :=
  Relation.ReflTransGen.mono h a b hab

private theorem ReachIn.mono {C₁ C₂ : Config} (hsub : C₁ ⊆ C₂) {x y : Cell}
    (h : ReachIn C₁ x y) : ReachIn C₂ x y :=
  rtg_mono (fun _ _ hs ↦ ⟨hsub hs.1, hsub hs.2.1, hs.2.2⟩) h

/-- Connected component of `x` in `C`. -/
private noncomputable def compOf (C : Config) (x : Cell) : Config :=
  have := Classical.decPred (fun y ↦ ReachIn C x y)
  C.filter (fun y ↦ ReachIn C x y)

private theorem mem_compOf_iff {C : Config} {x y : Cell} :
    y ∈ compOf C x ↔ y ∈ C ∧ ReachIn C x y := by
  classical
  simp [compOf]

private theorem compOf_subset (C : Config) (x : Cell) : compOf C x ⊆ C := by
  classical
  exact Finset.filter_subset _ _

private theorem self_mem_compOf {C : Config} {x : Cell} (hx : x ∈ C) : x ∈ compOf C x :=
  mem_compOf_iff.mpr ⟨hx, .refl⟩

private theorem compOf_eq_of_mem {C : Config} {x y : Cell} (hy : y ∈ compOf C x) :
    compOf C y = compOf C x := by
  ext z
  simp only [mem_compOf_iff]
  have hxy : ReachIn C x y := (mem_compOf_iff.mp hy).2
  exact ⟨fun ⟨hz, hyz⟩ ↦ ⟨hz, hxy.trans hyz⟩, fun ⟨hz, hxz⟩ ↦ ⟨hz, hxy.symm.trans hxz⟩⟩

private theorem no_edge_compOf {C : Config} {x a b : Cell}
    (ha : a ∈ compOf C x) (hbC : b ∈ C) (hadj : Adjacent a b) : b ∈ compOf C x := by
  have hxa := (mem_compOf_iff.mp ha).2
  exact mem_compOf_iff.mpr ⟨hbC, hxa.tail ⟨(mem_compOf_iff.mp ha).1, hbC, hadj⟩⟩

private theorem isConnected_compOf {C : Config} {x : Cell} (hx : x ∈ C) :
    IsConnected (compOf C x) := by
  rw [isConnected_iff]
  refine ⟨⟨x, self_mem_compOf hx⟩, fun u hu v hv ↦ ?_⟩
  have lift : ∀ {a b : Cell}, ReachIn C a b → a ∈ compOf C x → ReachIn (compOf C x) a b := by
    intro a b hab ha
    induction hab with
    | refl => exact .refl
    | @tail p q hpq hstep ih =>
      have hp : p ∈ compOf C x :=
        mem_compOf_iff.mpr ⟨hstep.1, (mem_compOf_iff.mp ha).2.trans hpq⟩
      have hq : q ∈ compOf C x := no_edge_compOf hp hstep.2.1 hstep.2.2
      exact ih.tail ⟨hp, hq, hstep.2.2⟩
  exact lift ((mem_compOf_iff.mp hu).2.symm.trans (mem_compOf_iff.mp hv).2) hu

/-- If `C` is connected, `u ∈ C`, `K` is a component of `C.erase u`, and `A = (C.erase u) \ K` is
nonempty, then `u` has at least one neighbor in `A`. -/
private theorem exists_neighbor_in_sdiff {C : Config} (hC : IsConnected C) {u x : Cell}
    (hu : u ∈ C) (hAne : ((C.erase u) \ compOf (C.erase u) x).Nonempty) :
    ∃ d : Dir, d.step u ∈ (C.erase u) \ compOf (C.erase u) x := by
  set K := compOf (C.erase u) x
  set A := (C.erase u) \ K
  obtain ⟨y, hyA⟩ := hAne
  have hyC : y ∈ C := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hyA).1
  have hreach : ReachIn C y u := ((isConnected_iff C).mp hC).2 y hyC u hu
  have hvisit : ∀ z, ReachIn C y z → z ∉ A → ∃ w ∈ A, Adjacent u w := by
    intro z hyz
    induction hyz with
    | refl => intro h; exact absurd hyA h
    | @tail r s _ hs ih =>
      intro hsA
      by_cases hrA : r ∈ A
      · by_cases hsu : s = u
        · exact ⟨r, hrA, hsu ▸ hs.2.2.symm⟩
        · have hs_er : s ∈ C.erase u := Finset.mem_erase.mpr ⟨hsu, hs.2.1⟩
          have hsnotK : s ∉ K := fun hsK ↦
            (Finset.mem_sdiff.mp hrA).2 (no_edge_compOf hsK (Finset.mem_sdiff.mp hrA).1 hs.2.2.symm)
          exact absurd (Finset.mem_sdiff.mpr ⟨hs_er, hsnotK⟩) hsA
      · exact ih hrA
  have hu_notA : u ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  obtain ⟨w, hwA, hadj⟩ := hvisit u hreach hu_notA
  obtain ⟨d, rfl⟩ := (adjacent_iff_exists_dir u w).mp hadj
  exact ⟨d, hwA⟩

/-- If `C` is connected, `v ∈ C`, and `M` is a connected component of `C.erase v`, then `C \ M`
is connected (contains `v`). -/
private theorem isConnected_sdiff_compOf {C : Config} (hC : IsConnected C) {v x : Cell}
    (hv : v ∈ C) :
    IsConnected (C \ compOf (C.erase v) x) := by
  set M := compOf (C.erase v) x
  have hvM : v ∉ M := fun h ↦ (Finset.mem_erase.mp (compOf_subset _ _ h)).1 rfl
  have hv_in : v ∈ C \ M := Finset.mem_sdiff.mpr ⟨hv, hvM⟩
  have to_v : ∀ u ∈ C \ M, ReachIn (C \ M) u v := by
    intro u hu
    have huC : u ∈ C := (Finset.mem_sdiff.mp hu).1
    have hreach : ReachIn C u v := ((isConnected_iff C).mp hC).2 u huC v hv
    suffices hgen : ∀ a b : Cell, ReachIn C a b → a ∈ C \ M →
        (b ∈ C \ M → ReachIn (C \ M) a b ∨ ReachIn (C \ M) a v) ∧
        (b ∈ M → ReachIn (C \ M) a v) by
      rcases (hgen u v hreach hu).1 hv_in with h | h <;> exact h
    intro a b hab ha
    induction hab with
    | refl => exact ⟨fun _ ↦ Or.inl .refl, fun h ↦ absurd h (Finset.mem_sdiff.mp ha).2⟩
    | @tail p q _ hstep ih =>
      constructor
      · intro hq_in
        by_cases hpM : p ∈ M
        · exact Or.inr (ih.2 hpM)
        · have hp_in : p ∈ C \ M := Finset.mem_sdiff.mpr ⟨hstep.1, hpM⟩
          rcases ih.1 hp_in with h1 | h2
          · exact Or.inl (h1.tail ⟨hp_in, hq_in, hstep.2.2⟩)
          · exact Or.inr h2
      · intro hqM
        by_cases hpv : p = v
        · rcases ih.1 (hpv ▸ hv_in) with h1 | h2
          · exact hpv ▸ h1
          · exact h2
        · have hp_er : p ∈ C.erase v := Finset.mem_erase.mpr ⟨hpv, hstep.1⟩
          exact ih.2 (no_edge_compOf hqM hp_er hstep.2.2.symm)
  rw [isConnected_iff]
  exact ⟨⟨v, hv_in⟩, fun a ha b hb ↦ (to_v a ha).trans (to_v b hb).symm⟩

/-- If `C` is connected, `M` is a component of `C.erase v`, `u ∈ M`, and `N` is a component of
`C.erase u` not containing `v`, then `N ⊆ M.erase u` (and hence `N.card < M.card`). -/
private theorem compOf_subset_erase_of_notMem {C : Config} (hC : IsConnected C) {v x u y : Cell}
    (hv : v ∈ C) (huM : u ∈ compOf (C.erase v) x)
    (hvN : v ∉ compOf (C.erase u) y) :
    compOf (C.erase u) y ⊆ (compOf (C.erase v) x).erase u := by
  set M := compOf (C.erase v) x
  set N := compOf (C.erase u) y
  have hS_conn : IsConnected (C \ M) := isConnected_sdiff_compOf hC hv
  have hvM : v ∉ M := fun h ↦ (Finset.mem_erase.mp (compOf_subset _ _ h)).1 rfl
  have hv_in : v ∈ C \ M := Finset.mem_sdiff.mpr ⟨hv, hvM⟩
  have hS_sub : C \ M ⊆ C.erase u := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun hzu ↦ (Finset.mem_sdiff.mp hz).2 (hzu ▸ huM),
      (Finset.mem_sdiff.mp hz).1⟩
  intro z hzN
  have hz_er : z ∈ C.erase u := compOf_subset _ _ hzN
  have hzu : z ≠ u := (Finset.mem_erase.mp hz_er).1
  have hzC : z ∈ C := Finset.mem_of_mem_erase hz_er
  refine Finset.mem_erase.mpr ⟨hzu, ?_⟩
  by_contra hznotM
  have hzS : z ∈ C \ M := Finset.mem_sdiff.mpr ⟨hzC, hznotM⟩
  have hreach_zv : ReachIn (C.erase u) z v :=
    ReachIn.mono hS_sub (((isConnected_iff (C \ M)).mp hS_conn).2 z hzS v hv_in)
  have hv_er : v ∈ C.erase u := hS_sub hv_in
  have hreach_yv : ReachIn (C.erase u) y v := (mem_compOf_iff.mp hzN).2.trans hreach_zv
  exact hvN (mem_compOf_iff.mpr ⟨hv_er, hreach_yv⟩)

/-! ### Orthogonal-Attachment Uniqueness and Minimal-Leaf Cut -/

/-- **Orthogonal-Attachment Lemma**: Let `Out` be a union of empty components of `ℤ³ \ C`,
`u ∈ C` with `Out (d_out.step u)`, and `K` a connected component of `C.erase u` disjoint from
`∂Out`. Then:
1. `a := d_out.neg.step u` belongs to `K` and is the unique neighbor of `u` in `K`.
2. Every neighbor `b = d_b.step u` of `u` in `C \ (K ∪ {u})` satisfies `d_out.Perp d_b`,
   and `e_bridge := d_b.step a = d_out.neg.step b` satisfies `e_bridge ∉ C` and `¬ Out e_bridge`. -/
private theorem ortho_attachment {C : Config} (hC : IsConnected C)
    {Out : Cell → Prop}
    (hOut_notMem : ∀ e, Out e → e ∉ C)
    (hOut_closed : ∀ x y, Out x → EmptyAdj C x y → Out y)
    {u x : Cell} {d_out : Dir}
    (hu : u ∈ C) (hOut_u : Out (d_out.step u)) (hx : x ∈ C.erase u)
    (hK_disj : ∀ k ∈ compOf (C.erase u) x, ∀ d : Dir, ¬ Out (d.step k)) :
    let K := compOf (C.erase u) x
    d_out.neg.step u ∈ K ∧
    (∀ w ∈ K, Adjacent u w → w = d_out.neg.step u) ∧
    (∀ d_b : Dir, d_b.step u ∈ C → d_b.step u ∉ K →
      d_out.Perp d_b ∧
      d_b.step (d_out.neg.step u) ∉ C ∧
      ¬ Out (d_b.step (d_out.neg.step u))) := by
  intro K
  have huniq : ∀ w ∈ K, Adjacent u w → w = d_out.neg.step u := by
    intro w hwK hadj
    obtain ⟨d, rfl⟩ := (adjacent_iff_exists_dir u w).mp hadj
    by_cases hd1 : d = d_out
    · subst hd1
      exact absurd (Finset.mem_of_mem_erase (compOf_subset _ _ hwK)) (hOut_notMem _ hOut_u)
    · by_cases hd2 : d = d_out.neg
      · rw [hd2]
      · have hperp : d_out.Perp d := by
          rw [Dir.perp_iff]
          exact ⟨Ne.symm hd1, fun h ↦ hd2 (by simpa using congrArg Dir.neg h.symm)⟩
        set c := d_out.step (d.step u)
        have hcomm : c = d.step (d_out.step u) := Dir.step_comm d_out d u
        by_cases hcC : c ∈ C
        · have hc_ne : c ≠ u := Dir.step_perp_ne_self hperp u
          have hcK : c ∈ K :=
            no_edge_compOf hwK (Finset.mem_erase.mpr ⟨hc_ne, hcC⟩) (adjacent_step d_out (d.step u))
          have hback : d.neg.step c = d_out.step u := by rw [hcomm]; simp
          exact absurd (hback ▸ hOut_u) (hK_disj c hcK d.neg)
        · have hcOut : Out c :=
            hOut_closed (d_out.step u) c hOut_u
              ((emptyAdj_iff C _ _).mpr ⟨hOut_notMem _ hOut_u, hcC,
                hcomm ▸ adjacent_step d (d_out.step u)⟩)
          exact absurd hcOut (hK_disj (d.step u) hwK d_out)
  have hex_nbr : ∃ w ∈ K, Adjacent u w := by
    have hreach : ReachIn C x u := ((isConnected_iff C).mp hC).2 x (Finset.mem_of_mem_erase hx) u hu
    have hxK : x ∈ K := self_mem_compOf hx
    have hvisit : ∀ z, ReachIn C x z → z ∉ K → ∃ w ∈ K, Adjacent u w := by
      intro z hxz
      induction hxz with
      | refl => intro h; exact absurd hxK h
      | @tail r s _ hs ih =>
        intro hsK
        by_cases hrK : r ∈ K
        · by_cases hsu : s = u
          · exact ⟨r, hrK, hsu ▸ hs.2.2.symm⟩
          · exact absurd (no_edge_compOf hrK (Finset.mem_erase.mpr ⟨hsu, hs.2.1⟩) hs.2.2) hsK
        · exact ih hrK
    have hu_notK : u ∉ K := fun h ↦ (Finset.mem_erase.mp (compOf_subset _ _ h)).1 rfl
    exact hvisit u hreach hu_notK
  obtain ⟨w₀, hw₀K, hw₀adj⟩ := hex_nbr
  have haK : d_out.neg.step u ∈ K := huniq w₀ hw₀K hw₀adj ▸ hw₀K
  refine ⟨haK, huniq, fun d_b hbC hbnotK ↦ ?_⟩
  have hdb_ne1 : d_b ≠ d_out := fun h ↦ hOut_notMem _ (h ▸ hOut_u) hbC
  have hdb_ne2 : d_b ≠ d_out.neg := fun h ↦ hbnotK (h ▸ haK)
  have hperp : d_out.Perp d_b := by
    rw [Dir.perp_iff]
    exact ⟨Ne.symm hdb_ne1, fun h ↦ hdb_ne2 (by simpa using congrArg Dir.neg h.symm)⟩
  set e := d_b.step (d_out.neg.step u)
  have he_notC : e ∉ C := by
    intro heC
    have he_ne_u : e ≠ u := Dir.step_perp_ne_self hperp.neg_left.symm u
    have heK : e ∈ K :=
      no_edge_compOf haK (Finset.mem_erase.mpr ⟨he_ne_u, heC⟩) (adjacent_step d_b _)
    have hb_ne_u : d_b.step u ≠ u := Dir.step_ne_self d_b u
    have he_adj_b : Adjacent e (d_b.step u) := by
      have hstep_inv : d_out.step (d_out.neg.step u) = u := by
        simpa [Dir.neg_neg] using Dir.step_neg_step d_out.neg u
      have : d_out.step e = d_b.step u := by
        simp only [e, Dir.step_comm d_out d_b, hstep_inv]
      exact this ▸ adjacent_step d_out e
    exact hbnotK (no_edge_compOf heK (Finset.mem_erase.mpr ⟨hb_ne_u, hbC⟩) he_adj_b)
  have he_notOut : ¬ Out e := hK_disj (d_out.neg.step u) haK d_b
  exact ⟨hperp, he_notC, he_notOut⟩

/-- **Minimal-Leaf Cut Lemma**: given a connected configuration `C`, an empty-component union `Out`,
a subset `M₀ ⊆ C` with at least one cut-component `(v₀, x₀)` inside `M₀` meeting `∂Out`, if every
module of `M₀ ∩ ∂Out` is articulate in `C`, then there exists `u₁ ∈ M₀ ∩ ∂Out` such that
`C.erase u₁` splits into exactly two connected components: `A₁` (containing `C \ M₀`) and a
nonempty `K₁ ⊆ M₀.erase u₁` disjoint from `∂Out`. -/
private theorem exists_minimal_leaf_cut {C : Config} (hC : IsConnected C)
    {Out : Cell → Prop}
    (hOut_notMem : ∀ e, Out e → e ∉ C)
    (hOut_closed : ∀ x y, Out x → EmptyAdj C x y → Out y)
    {M₀ : Config} (hM₀_sub : M₀ ⊆ C)
    (hM₀_art : ∀ w ∈ M₀, (∃ d : Dir, Out (d.step w)) → ¬ IsNonarticulate C w)
    (hseed : ∃ v₀ ∈ C, ∃ x₀ ∈ C.erase v₀,
      compOf (C.erase v₀) x₀ ⊆ M₀ ∧ ∃ w ∈ compOf (C.erase v₀) x₀, ∃ d : Dir, Out (d.step w)) :
    ∃ (u₁ : Cell) (d₁ : Dir) (x₁ : Cell),
      u₁ ∈ M₀ ∧ Out (d₁.step u₁) ∧ x₁ ∈ C.erase u₁ ∧
      let K₁ := compOf (C.erase u₁) x₁
      K₁ ⊆ M₀.erase u₁ ∧
      (∀ k ∈ K₁, ∀ d : Dir, ¬ Out (d.step k)) ∧
      IsConnected (C \ K₁) ∧
      IsConnected ((C.erase u₁) \ K₁) ∧
      C \ M₀ ⊆ (C.erase u₁) \ K₁ ∧
      (∀ w ∈ (C.erase u₁) \ K₁, ∀ z ∈ K₁, ¬ Adjacent w z) := by
  classical
  let Good (n : ℕ) : Prop :=
    ∃ v ∈ C, ∃ x ∈ C.erase v,
      (compOf (C.erase v) x).card = n ∧
      compOf (C.erase v) x ⊆ M₀ ∧
      ∃ w ∈ compOf (C.erase v) x, ∃ d : Dir, Out (d.step w)
  have hex : ∃ n, Good n := by
    rcases hseed with ⟨v₀, hv₀, x₀, hx₀, hsub, hw⟩
    exact ⟨(compOf (C.erase v₀) x₀).card, v₀, hv₀, x₀, hx₀, rfl, hsub, hw⟩
  obtain ⟨v, hvC, x, hx_er, hMcard, hM_sub, u₁, hu₁M, d₁, hd₁_out⟩ := Nat.find_spec hex
  set M := compOf (C.erase v) x
  have hu₁M₀ : u₁ ∈ M₀ := hM_sub hu₁M
  have hu₁C : u₁ ∈ C := hM₀_sub hu₁M₀
  have hu₁_not_na : ¬ IsNonarticulate C u₁ := hM₀_art u₁ hu₁M₀ ⟨d₁, hd₁_out⟩
  have hv_ne_u₁ : v ≠ u₁ := fun h ↦ (Finset.mem_erase.mp (compOf_subset _ _ hu₁M)).1 h.symm
  have hv_er_u₁ : v ∈ C.erase u₁ := Finset.mem_erase.mpr ⟨hv_ne_u₁, hvC⟩
  set A₁ := compOf (C.erase u₁) v
  have hex_out_A₁ : ∃ x₁ ∈ C.erase u₁, x₁ ∉ A₁ := by
    by_contra hall
    push Not at hall
    have hA₁_eq : A₁ = C.erase u₁ := Finset.Subset.antisymm (compOf_subset _ _) hall
    have hconn : IsConnected (C.erase u₁) := hA₁_eq ▸ isConnected_compOf hv_er_u₁
    exact hu₁_not_na ((isNonarticulate_iff C u₁).mpr ⟨hu₁C, hconn⟩)
  obtain ⟨x₁, hx₁_er, hx₁_notA₁⟩ := hex_out_A₁
  set K₁ := compOf (C.erase u₁) x₁
  have hv_notK₁ : v ∉ K₁ := fun hvK₁ ↦ by
    have heq : A₁ = K₁ := compOf_eq_of_mem hvK₁
    exact hx₁_notA₁ (heq ▸ self_mem_compOf hx₁_er)
  have hK₁_sub_M : K₁ ⊆ M.erase u₁ :=
    compOf_subset_erase_of_notMem hC hvC hu₁M hv_notK₁
  have hK₁_sub_M₀ : K₁ ⊆ M₀.erase u₁ := fun z hz ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hK₁_sub_M hz)).1,
      hM_sub (Finset.mem_of_mem_erase (hK₁_sub_M hz))⟩
  have hK₁_lt : K₁.card < Nat.find hex := by
    rw [← hMcard]
    calc K₁.card ≤ (M.erase u₁).card := Finset.card_le_card hK₁_sub_M
      _ < M.card := Finset.card_erase_lt_of_mem hu₁M
  have hK₁_disj : ∀ k ∈ K₁, ∀ d : Dir, ¬ Out (d.step k) := by
    intro k hk d hd
    have hK₁_sub_M₀' : K₁ ⊆ M₀ := fun z hz ↦ Finset.mem_of_mem_erase (hK₁_sub_M₀ hz)
    exact Nat.find_min hex hK₁_lt ⟨u₁, hu₁C, x₁, hx₁_er, rfl, hK₁_sub_M₀', k, hk, d, hd⟩
  have ha_K₁ : d₁.neg.step u₁ ∈ K₁ :=
    (ortho_attachment hC hOut_notMem hOut_closed hu₁C hd₁_out hx₁_er hK₁_disj).1
  have hA₁_eq_sdiff : (C.erase u₁) \ K₁ = A₁ := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz_er, hz_notK₁⟩ := Finset.mem_sdiff.mp hz
      by_contra hz_notA₁
      set K' := compOf (C.erase u₁) z
      have hv_notK' : v ∉ K' := fun hvK' ↦ by
        have heq : A₁ = K' := compOf_eq_of_mem hvK'
        exact hz_notA₁ (heq ▸ self_mem_compOf hz_er)
      have hK'_sub_M : K' ⊆ M.erase u₁ :=
        compOf_subset_erase_of_notMem hC hvC hu₁M hv_notK'
      have hK'_lt : K'.card < Nat.find hex := by
        rw [← hMcard]
        calc K'.card ≤ (M.erase u₁).card := Finset.card_le_card hK'_sub_M
          _ < M.card := Finset.card_erase_lt_of_mem hu₁M
      have hK'_disj : ∀ k ∈ K', ∀ d : Dir, ¬ Out (d.step k) := by
        intro k hk d hd
        have hK'_sub_M₀ : K' ⊆ M₀ := fun q hq ↦ hM_sub (Finset.mem_of_mem_erase (hK'_sub_M hq))
        exact Nat.find_min hex hK'_lt ⟨u₁, hu₁C, z, hz_er, rfl, hK'_sub_M₀, k, hk, d, hd⟩
      have ha_K' : d₁.neg.step u₁ ∈ K' :=
        (ortho_attachment hC hOut_notMem hOut_closed hu₁C hd₁_out hz_er hK'_disj).1
      have hK'_eq : K' = K₁ := (compOf_eq_of_mem ha_K').symm.trans (compOf_eq_of_mem ha_K₁)
      exact hz_notK₁ (hK'_eq ▸ self_mem_compOf hz_er)
    · intro hzA₁
      refine Finset.mem_sdiff.mpr ⟨compOf_subset _ _ hzA₁, fun hzK₁ ↦ ?_⟩
      have hA₁K₁ : A₁ = K₁ := (compOf_eq_of_mem hzA₁).symm.trans (compOf_eq_of_mem hzK₁)
      exact hv_notK₁ (hA₁K₁ ▸ self_mem_compOf hv_er_u₁)
  refine ⟨u₁, d₁, x₁, hu₁M₀, hd₁_out, hx₁_er, hK₁_sub_M₀, hK₁_disj,
    isConnected_sdiff_compOf hC hu₁C, hA₁_eq_sdiff ▸ isConnected_compOf hv_er_u₁, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzC, hznotM₀⟩ := Finset.mem_sdiff.mp hz
    have hzu₁ : z ≠ u₁ := fun h ↦ hznotM₀ (h ▸ hu₁M₀)
    have hznotK₁ : z ∉ K₁ := fun h ↦ hznotM₀ (Finset.mem_of_mem_erase (hK₁_sub_M₀ h))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzu₁, hzC⟩, hznotK₁⟩
  · intro w hw z hz hadj
    exact (Finset.mem_sdiff.mp hw).2 (no_edge_compOf hz (Finset.mem_sdiff.mp hw).1 hadj.symm)

/-! ### Trace Concatenation, Connectivity Invariants, and Static-Boundary Lifting -/

/-- A single valid move preserves cardinality and connectivity. -/
private theorem validMove_card_and_conn {X Y : Config} (hmv : ValidMove X Y) :
    Y.card = X.card ∧ IsConnected Y := by
  obtain ⟨a, b, hstep, rfl⟩ := (validMove_iff X Y).mp hmv
  have haX : a ∈ X := by
    rcases hstep with hs | hc
    · exact ((isSlide_iff_dir X a b).mp hs).1
    · exact ((isConvexTransition_iff_dir X a b).mp hc).1
  have hbX : b ∉ X := by
    rcases hstep with hs | hc
    · exact ((isSlide_iff_dir X a b).mp hs).2.1
    · exact ((isConvexTransition_iff_dir X a b).mp hc).2.1
  have hXer : IsConnected (X.erase a) := by
    rcases hstep with hs | hc
    · exact ((isSlide_iff_dir X a b).mp hs).2.2.1
    · exact ((isConvexTransition_iff_dir X a b).mp hc).2.2.1
  have hb_not_er : b ∉ X.erase a := fun h ↦ hbX (Finset.mem_of_mem_erase h)
  have hcard : (insert b (X.erase a)).card = X.card := by
    rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem haX]
    have hpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨a, haX⟩
    omega
  have hconn : IsConnected (insert b (X.erase a)) := by
    rcases hstep with hs | hc
    · obtain ⟨_, _, _, d₁, d₂, hperp, rfl, _, h2⟩ := (isSlide_iff_dir X a b).mp hs
      have hne : d₁.step (d₂.step a) ≠ a := Dir.step_perp_ne_self hperp a
      have hmem : d₁.step (d₂.step a) ∈ X.erase a := Finset.mem_erase.mpr ⟨hne, h2⟩
      have hadj : Adjacent (d₁.step (d₂.step a)) (d₁.step a) := by
        rw [Dir.step_comm d₁ d₂ a]; exact (adjacent_step d₂ (d₁.step a)).symm
      exact hXer.insert_of_adj hmem hadj
    · obtain ⟨_, _, _, d₁, d₂, hperp, h1, _, rfl⟩ := (isConvexTransition_iff_dir X a b).mp hc
      have hne : d₁.step a ≠ a := Dir.step_ne_self d₁ a
      have hmem : d₁.step a ∈ X.erase a := Finset.mem_erase.mpr ⟨hne, h1⟩
      have hadj : Adjacent (d₁.step a) (d₁.step (d₂.step a)) := by
        rw [Dir.step_comm d₁ d₂ a]; exact adjacent_step d₂ (d₁.step a)
      exact hXer.insert_of_adj hmem hadj
  exact ⟨hcard, hconn⟩

/-- Every configuration in a valid trace starting from `A` has the same cardinality as `A`,
and is connected whenever `A` is connected. -/
private theorem isValidTrace_card_and_conn {t : List Config} {A : Config}
    (ht : IsValidTrace t) (hh : t.head? = some A) (hA : IsConnected A) :
    ∀ X ∈ t, X.card = A.card ∧ IsConnected X := by
  induction t generalizing A with
  | nil => exact absurd rfl ht.nonempty
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hXxs
    · exact ⟨rfl, hA⟩
    · cases xs with
      | nil => simp at hXxs
      | cons y ys =>
        obtain ⟨hxy, hrest⟩ := isValidTrace_cons_cons.mp ht
        obtain ⟨hcard_y, hconn_y⟩ := validMove_card_and_conn hxy
        obtain ⟨hcard_X, hconn_X⟩ := ih hrest rfl hconn_y X hXxs
        exact ⟨hcard_X.trans hcard_y, hconn_X⟩

/-- Concatenate two valid traces whose meeting endpoint coincides. -/
private theorem isValidTrace_append_overlap {t₁ t₂ : List Config} {A B C : Config}
    (h₁ : IsValidTrace t₁) (h₂ : IsValidTrace t₂)
    (hh₁ : t₁.head? = some A) (hl₁ : t₁.getLast? = some B)
    (hh₂ : t₂.head? = some B) (hl₂ : t₂.getLast? = some C) :
    ∃ t : List Config,
      IsValidTrace t ∧ t.head? = some A ∧ t.getLast? = some C ∧
      traceMoves t = traceMoves t₁ + traceMoves t₂ ∧
      ∀ X ∈ t, X ∈ t₁ ∨ X ∈ t₂ := by
  induction t₁ generalizing A with
  | nil => exact absurd rfl h₁.nonempty
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh₁
    subst x
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl₁
      subst hl₁
      refine ⟨t₂, h₂, hh₂, hl₂, by simp, fun X hX ↦ Or.inr hX⟩
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := isValidTrace_cons_cons.mp h₁
      have hl₁' : (y :: ys).getLast? = some B := by simpa using hl₁
      obtain ⟨t, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ := ih hrest rfl hl₁'
      cases t with
      | nil => exact absurd rfl ht_val.nonempty
      | cons z zs =>
        simp only [List.head?_cons, Option.some.injEq] at ht_head
        subst z
        refine ⟨A :: y :: zs, isValidTrace_cons_cons.mpr ⟨hxy, ht_val⟩, rfl, ?_, ?_, ?_⟩
        · simpa using ht_last
        · rw [traceMoves_cons_cons, traceMoves_cons_cons, ht_moves]; omega
        · intro X hX
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact Or.inl List.mem_cons_self
          · rcases ht_mem X hX' with h1 | h2
            · exact Or.inl (List.mem_cons_of_mem A h1)
            · exact Or.inr h2

/-- Prepending a single valid move to a valid trace. -/
private theorem isValidTrace_cons_move {A B C : Config} {t : List Config}
    (hmv : ValidMove A B) (ht : IsValidTrace t)
    (hh : t.head? = some B) (hl : t.getLast? = some C) :
    ∃ t' : List Config,
      IsValidTrace t' ∧ t'.head? = some A ∧ t'.getLast? = some C ∧
      traceMoves t' = traceMoves t + 1 ∧
      ∀ X ∈ t', X = A ∨ X ∈ t := by
  cases t with
  | nil => exact absurd rfl ht.nonempty
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst x
    refine ⟨A :: B :: xs, isValidTrace_cons_cons.mpr ⟨hmv, ht⟩, rfl, by simpa using hl,
      traceMoves_cons_cons A B xs, fun X hX ↦ ?_⟩
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact Or.inl rfl
    · exact Or.inr hX'

/-- Moving a nonarticulate module `m` with empty neighbor `d₀.step m` and orthogonal occupied
neighbor `d_b.step m` enters the empty component of `d₀.step m` in 1 move onto a boundary face
of `C \ {m}` bordering that same empty component. -/
private theorem move_into_cavity_one_step {C : Config} {m : Cell} {d₀ d_b : Dir}
    (hm_na : IsNonarticulate C m)
    (hd₀ : d₀.step m ∉ C) (hdb : d_b.step m ∈ C) (hperp : d₀.Perp d_b) :
    let D := C.erase m
    ∃ f_entry : Cell × Dir,
      f_entry ∈ boundaryFaces C ∧ f_entry.1 ≠ m ∧
      SameEmptyComp C (d₀.step m) (f_entry.2.step f_entry.1) ∧
      ValidMove C (insert (f_entry.2.step f_entry.1) D) := by
  intro D
  have hmC : m ∈ C := ((isNonarticulate_iff C m).mp hm_na).1
  have hD : IsConnected D := ((isNonarticulate_iff C m).mp hm_na).2
  have hb_ne_m : d_b.step m ≠ m := Dir.step_ne_self d_b m
  by_cases hcorner : d₀.step (d_b.step m) ∈ C
  · have hslide : IsSlide C m (d₀.step m) := by
      rw [isSlide_iff_dir]
      exact ⟨hmC, hd₀, hD, d₀, d_b, hperp, rfl, hdb, hcorner⟩
    have hc_ne_m : d₀.step (d_b.step m) ≠ m := Dir.step_perp_ne_self hperp m
    have hback : d_b.neg.step (d₀.step (d_b.step m)) = d₀.step m := by
      rw [Dir.step_comm d_b.neg d₀, Dir.step_neg_step]
    refine ⟨(d₀.step (d_b.step m), d_b.neg), ?_, hc_ne_m, ?_, ?_⟩
    · rw [mem_boundaryFaces]; exact ⟨hcorner, by rwa [hback]⟩
    · rw [hback]; exact SameEmptyComp.refl hd₀
    · rw [hback]; exact ValidMove.of_slide hslide
  · have hcomm : d₀.step (d_b.step m) = d_b.step (d₀.step m) := Dir.step_comm d₀ d_b m
    have hconv : IsConvexTransition C m (d₀.step (d_b.step m)) := by
      rw [isConvexTransition_iff_dir]
      exact ⟨hmC, hcorner, hD, d_b, d₀, hperp.symm, hdb, hd₀, hcomm⟩
    refine ⟨(d_b.step m, d₀), ?_, hb_ne_m, ?_, ValidMove.of_convexTransition hconv⟩
    · rw [mem_boundaryFaces]; exact ⟨hdb, hcorner⟩
    · exact SameEmptyComp.of_adj hd₀ hcorner (hcomm ▸ adjacent_step d_b (d₀.step m))

/-- Lifting a valid move on `X` to `insert m₁ X` when `m₁` is an untouched static outer module
whose neighbors in `X` never move. -/
private theorem validMove_insert_static {X Y : Config} {m₁ w : Cell}
    (hmv : ValidMove X Y) (hm₁X : m₁ ∉ X) (hm₁Y : m₁ ∉ Y)
    (hwX : w ∈ X) (hwY : w ∈ Y) (hm₁w : Adjacent m₁ w)
    (hno_adj_move : ∀ p ∈ X, p ∉ Y → ¬ Adjacent p m₁) :
    ValidMove (insert m₁ X) (insert m₁ Y) := by
  obtain ⟨a, b, hstep, rfl⟩ := (validMove_iff X Y).mp hmv
  have haX : a ∈ X := by
    rcases hstep with hs | hc
    · exact ((isSlide_iff_dir X a b).mp hs).1
    · exact ((isConvexTransition_iff_dir X a b).mp hc).1
  have hbX : b ∉ X := by
    rcases hstep with hs | hc
    · exact ((isSlide_iff_dir X a b).mp hs).2.1
    · exact ((isConvexTransition_iff_dir X a b).mp hc).2.1
  have hab : a ≠ b := fun h ↦ hbX (h ▸ haX)
  have ha_notY : a ∉ insert b (X.erase a) := by simp [hab]
  have ham₁ : a ≠ m₁ := fun h ↦ hm₁X (h ▸ haX)
  have hbm₁ : b ≠ m₁ := fun h ↦ hm₁Y (h ▸ Finset.mem_insert_self b _)
  have hwa : w ≠ a := fun h ↦ ha_notY (h ▸ hwY)
  have hwer : w ∈ X.erase a := Finset.mem_erase.mpr ⟨hwa, hwX⟩
  have hconn_er : IsConnected ((insert m₁ X).erase a) := by
    have hX_er : IsConnected (X.erase a) := by
      rcases hstep with hs | hc
      · exact ((isSlide_iff_dir X a b).mp hs).2.2.1
      · exact ((isConvexTransition_iff_dir X a b).mp hc).2.2.1
    have heq : (insert m₁ X).erase a = insert m₁ (X.erase a) :=
      Finset.erase_insert_of_ne ham₁.symm
    rw [heq]
    exact hX_er.insert_of_adj hwer hm₁w.symm
  have heq_target : insert m₁ (insert b (X.erase a)) = insert b ((insert m₁ X).erase a) := by
    rw [Finset.erase_insert_of_ne ham₁.symm, Finset.insert_comm]
  rw [heq_target]
  rcases hstep with hs | hc
  · obtain ⟨_, _, _, d₁, d₂, hperp, rfl, h1, h2⟩ := (isSlide_iff_dir X a b).mp hs
    refine ValidMove.of_slide ((isSlide_iff_dir (insert m₁ X) a (d₁.step a)).mpr
      ⟨Finset.mem_insert_of_mem haX, ?_, hconn_er, d₁, d₂, hperp, rfl,
        Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩)
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hmem
    · exact hbm₁ heq
    · exact hbX hmem
  · obtain ⟨_, _, _, d₁, d₂, hperp, h1, h2, rfl⟩ := (isConvexTransition_iff_dir X a b).mp hc
    have h2_not : d₂.step a ∉ insert m₁ X := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hmem
      · exact hno_adj_move a haX ha_notY (heq ▸ adjacent_step d₂ a)
      · exact h2 hmem
    refine ValidMove.of_convexTransition
      ((isConvexTransition_iff_dir (insert m₁ X) a (d₁.step (d₂.step a))).mpr
        ⟨Finset.mem_insert_of_mem haX, ?_, hconn_er, d₁, d₂, hperp,
          Finset.mem_insert_of_mem h1, h2_not, rfl⟩)
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hmem
    · exact hbm₁ heq
    · exact hbX hmem

/-! ### Core `LocateAndFree` Recursion and Lemma 2 (`lem:buildMusketeers`) -/

/-- Available boundary faces of `C` whose empty cell does not lie in `Out`. -/
private noncomputable def availFaces (C : Config) (Out : Cell → Prop) : Finset (Cell × Dir) :=
  have := Classical.decPred Out
  (boundaryFaces C).filter (fun f ↦ ¬ Out (f.2.step f.1))

private theorem mem_availFaces_iff {C : Config} {Out : Cell → Prop} {f : Cell × Dir} :
    f ∈ availFaces C Out ↔ f ∈ boundaryFaces C ∧ ¬ Out (f.2.step f.1) := by
  classical
  simp [availFaces]

/-- Recursive core of `LocateAndFree` (`main.tex:305-310`): given a cut vertex `u ∈ C` touching
`Out` at `d_out.step u`, a connected component `K` of `C.erase u` disjoint from `∂Out` whose
complement `A₀ = (C.erase u) \ K` is nonempty and connected, reconfigures `C` to `C'` in at most
`(availFaces C Out).card` moves such that `u` becomes nonarticulate in `C'`, no module outside
`K` vacates, and no cell in `Out` is ever occupied. -/
private theorem locateAndFree_aux :
    ∀ (n : ℕ) (C : Config) (Out : Cell → Prop) (u x : Cell) (d_out : Dir),
      IsConnected C →
      (∀ e, Out e → e ∉ C) →
      (∀ a b, Out a → EmptyAdj C a b → Out b) →
      u ∈ C → Out (d_out.step u) → x ∈ C.erase u →
      let K := compOf (C.erase u) x
      K.card ≤ n →
      (∀ k ∈ K, ∀ d : Dir, ¬ Out (d.step k)) →
      IsConnected ((C.erase u) \ K) →
      ∃ (C' : Config) (trace : List Config),
        IsValidTrace trace ∧ trace.head? = some C ∧ trace.getLast? = some C' ∧
        traceMoves trace ≤ (availFaces C Out).card ∧
        IsNonarticulate C' u ∧
        (∀ X ∈ trace, C \ K ⊆ X ∧ ∀ e, Out e → e ∉ X) := by
  intro n
  induction n with
  | zero =>
    intro C Out u x d_out _ _ _ _ _ hx K hcard _ _
    have hpos : 0 < K.card := Finset.card_pos.mpr ⟨x, self_mem_compOf hx⟩
    omega
  | succ n ih =>
    classical
    intro C Out u x d_out hC hOut_notMem hOut_closed huC hOut_u hx_er K hKcard hK_disj hA₀_conn
    set A₀ := (C.erase u) \ K
    have hOA := ortho_attachment hC hOut_notMem hOut_closed huC hOut_u hx_er hK_disj
    set a := d_out.neg.step u
    have haK : a ∈ K := hOA.1
    obtain ⟨d_b, hbA₀⟩ := exists_neighbor_in_sdiff hC huC hA₀_conn.nonempty
    set b := d_b.step u
    have hbC : b ∈ C := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hbA₀).1
    have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbA₀).2
    obtain ⟨hperp, he_notC, he_notOut⟩ := hOA.2.2 d_b hbC hb_notK
    set e_bridge := d_b.step a
    have he_eq_b : d_out.neg.step b = e_bridge := by
      simp only [e_bridge, a, b, Dir.step_comm d_out.neg d_b]
    -- Putting a cube at `e_bridge` after moving a nonarticulate `m ∈ K` from `C₁` frees `u`!
    have hfree_u : ∀ (C₁ : Config) (m : Cell),
        IsNonarticulate C₁ m → m ∈ K →
        C \ K ⊆ C₁ → (∀ e, Out e → e ∉ C₁) → e_bridge ∉ C₁ →
        IsNonarticulate (insert e_bridge (C₁.erase m)) u := by
      intro C₁ m hm_na hmK hsubC₁ hOutC₁ he_notC₁
      set C₂ := insert e_bridge (C₁.erase m)
      have hu_notK : u ∉ K := fun h ↦ (Finset.mem_erase.mp (compOf_subset _ _ h)).1 rfl
      have hu_in_sdiff : u ∈ C \ K := Finset.mem_sdiff.mpr ⟨huC, hu_notK⟩
      have hu_ne_m : u ≠ m := fun h ↦ hu_notK (h ▸ hmK)
      have huC₂ : u ∈ C₂ := Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hu_ne_m, hsubC₁ hu_in_sdiff⟩)
      have hA₀_sub_C₂er : A₀ ⊆ C₂.erase u := by
        intro z hz
        have hz_er : z ∈ C.erase u := (Finset.mem_sdiff.mp hz).1
        have hz_notK : z ∉ K := (Finset.mem_sdiff.mp hz).2
        have hzu : z ≠ u := (Finset.mem_erase.mp hz_er).1
        have hzm : z ≠ m := fun h ↦ hz_notK (h ▸ hmK)
        have hzC₁ : z ∈ C₁ := hsubC₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz_er, hz_notK⟩)
        exact Finset.mem_erase.mpr
          ⟨hzu, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzm, hzC₁⟩)⟩
      have hb_in_C₂er : b ∈ C₂.erase u := hA₀_sub_C₂er hbA₀
      have he_ne_u : e_bridge ≠ u := Dir.step_perp_ne_self hperp.neg_left.symm u
      have he_in_C₂er : e_bridge ∈ C₂.erase u :=
        Finset.mem_erase.mpr ⟨he_ne_u, Finset.mem_insert_self e_bridge _⟩
      have he_adj_b : Adjacent e_bridge b := he_eq_b ▸ (adjacent_step d_out.neg b).symm
      have he_to_b : ReachIn (C₂.erase u) e_bridge b :=
        Relation.ReflTransGen.single ⟨he_in_C₂er, hb_in_C₂er, he_adj_b⟩
      have hC₁er_conn : IsConnected (C₁.erase m) := ((isNonarticulate_iff C₁ m).mp hm_na).2
      have to_b : ∀ z ∈ C₂.erase u, ReachIn (C₂.erase u) z b := by
        intro z hz
        by_cases hze : z = e_bridge
        · exact hze ▸ he_to_b
        · have hzC₁er : z ∈ C₁.erase m := by
            have := Finset.mem_of_mem_erase hz
            rcases Finset.mem_insert.mp this with rfl | hmem
            · exact absurd rfl hze
            · exact hmem
          have hbC₁er : b ∈ C₁.erase m :=
            Finset.mem_erase.mpr ⟨fun h ↦ hb_notK (h ▸ hmK),
              hsubC₁ (Finset.mem_sdiff.mpr ⟨hbC, hb_notK⟩)⟩
          have hreach := ((isConnected_iff (C₁.erase m)).mp hC₁er_conn).2 z hzC₁er b hbC₁er
          suffices hdetour : ∀ p q : Cell, ReachIn (C₁.erase m) p q → p ∈ C₂.erase u →
              (q ∈ C₂.erase u → ReachIn (C₂.erase u) p q ∨ ReachIn (C₂.erase u) p b) ∧
              (q = u → ReachIn (C₂.erase u) p b) by
            rcases (hdetour z b hreach hz).1 hb_in_C₂er with h | h <;> exact h
          intro p q hpq hp
          induction hpq with
          | refl => exact ⟨fun _ ↦ Or.inl .refl, fun h ↦ absurd h (Finset.mem_erase.mp hp).1⟩
          | @tail r s _ hstep ih' =>
            have hstep_b : ∀ w ∈ C₁.erase m, Adjacent w u → ReachIn (C₂.erase u) w b := by
              intro w hwC₁er hwu
              have hwu_ne : w ≠ u := hwu.ne
              have hwC₂er : w ∈ C₂.erase u :=
                Finset.mem_erase.mpr ⟨hwu_ne, Finset.mem_insert_of_mem hwC₁er⟩
              by_cases hwC : w ∈ C
              · by_cases hwK : w ∈ K
                · have hwa : w = a := hOA.2.1 w hwK hwu.symm
                  subst hwa
                  exact Relation.ReflTransGen.head
                    ⟨hwC₂er, he_in_C₂er, adjacent_step d_b a⟩ he_to_b
                · have hwA₀ : w ∈ A₀ :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwu_ne, hwC⟩, hwK⟩
                  exact ReachIn.mono hA₀_sub_C₂er
                    (((isConnected_iff A₀).mp hA₀_conn).2 w hwA₀ b hbA₀)
              · obtain ⟨d_w, rfl⟩ := (adjacent_iff_exists_dir u w).mp hwu.symm
                have hw_notOut : ¬ Out (d_w.step u) :=
                  fun ho ↦ hOutC₁ _ ho (Finset.mem_of_mem_erase hwC₁er)
                have hdw_ne1 : d_w ≠ d_out := fun h ↦ hw_notOut (h ▸ hOut_u)
                have hdw_ne2 : d_w ≠ d_out.neg := fun h ↦ hwC (h ▸ Finset.mem_of_mem_erase
                  (compOf_subset _ _ haK))
                have hdw_perp : d_out.Perp d_w := by
                  rw [Dir.perp_iff]
                  exact ⟨Ne.symm hdw_ne1, fun h ↦ hdw_ne2 (by simpa using congrArg Dir.neg h.symm)⟩
                set y_out := d_out.step (d_w.step u)
                have hy_comm : y_out = d_w.step (d_out.step u) := Dir.step_comm d_out d_w u
                have hyC : y_out ∈ C := by
                  by_contra hynotC
                  have hyOut : Out y_out :=
                    hOut_closed (d_out.step u) y_out hOut_u
                      ((emptyAdj_iff C _ _).mpr ⟨hOut_notMem _ hOut_u, hynotC,
                        hy_comm ▸ adjacent_step d_w (d_out.step u)⟩)
                  have hwOut : Out (d_w.step u) :=
                    hOut_closed y_out (d_w.step u) hyOut
                      ((emptyAdj_iff C _ _).mpr ⟨hynotC, hwC, (adjacent_step d_out _).symm⟩)
                  exact hw_notOut hwOut
                have hy_ne_u : y_out ≠ u := Dir.step_perp_ne_self hdw_perp u
                have hy_notK : y_out ∉ K := fun hyK ↦ by
                  have hback : d_w.neg.step y_out = d_out.step u := by rw [hy_comm]; simp
                  exact hK_disj y_out hyK d_w.neg (hback ▸ hOut_u)
                have hyA₀ : y_out ∈ A₀ :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne_u, hyC⟩, hy_notK⟩
                exact Relation.ReflTransGen.head
                  ⟨hwC₂er, hA₀_sub_C₂er hyA₀, adjacent_step d_out _⟩
                  (ReachIn.mono hA₀_sub_C₂er
                    (((isConnected_iff A₀).mp hA₀_conn).2 y_out hyA₀ b hbA₀))
            constructor
            · intro hs_in
              by_cases hru : r = u
              · exact Or.inr (ih'.2 hru)
              · have hr_in : r ∈ C₂.erase u :=
                  Finset.mem_erase.mpr ⟨hru, Finset.mem_insert_of_mem hstep.1⟩
                rcases ih'.1 hr_in with h1 | h2
                · exact Or.inl (h1.tail ⟨hr_in, hs_in, hstep.2.2⟩)
                · exact Or.inr h2
            · intro hsu
              have hru : r ≠ u := hsu ▸ hstep.2.2.ne
              have hr_in : r ∈ C₂.erase u :=
                Finset.mem_erase.mpr ⟨hru, Finset.mem_insert_of_mem hstep.1⟩
              rcases ih'.1 hr_in with h1 | h2
              · exact h1.trans (hstep_b r hstep.1 (hsu ▸ hstep.2.2))
              · exact h2
      refine (isNonarticulate_iff C₂ u).mpr ⟨huC₂, (isConnected_iff (C₂.erase u)).mpr
        ⟨⟨b, hb_in_C₂er⟩, fun p hp q hq ↦ (to_b p hp).trans (to_b q hq).symm⟩⟩
    -- Base Case vs Recursive Case!
    by_cases hbase : ∃ m ∈ K, IsNonarticulate C m ∧ ∃ d : Dir, SameEmptyComp C e_bridge (d.step m)
    · obtain ⟨m, hmK, hm_na, d_m, hsame_m⟩ := hbase
      set D := C.erase m
      have hmC : m ∈ C := Finset.mem_of_mem_erase (compOf_subset _ _ hmK)
      have hD : IsConnected D := ((isNonarticulate_iff C m).mp hm_na).2
      have hCD : insert m D = C := Finset.insert_erase hmC
      obtain ⟨w₀, hw₀D, hw₀adj⟩ : ∃ w₀ ∈ D, Adjacent w₀ m := by
        obtain ⟨y, hyD⟩ := hD.nonempty
        have hyC : y ∈ C := Finset.mem_of_mem_erase hyD
        have hym : y ≠ m := (Finset.mem_erase.mp hyD).1
        have hreach := ((isConnected_iff C).mp hC).2 m hmC y hyC
        cases hreach using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd rfl hym
        | @head _ q hstep _ =>
          exact ⟨q, Finset.mem_erase.mpr ⟨hstep.2.2.ne.symm, hstep.2.1⟩, hstep.2.2.symm⟩
      obtain ⟨d₀, hd₀_eq⟩ := (adjacent_iff_exists_dir w₀ m).mp hw₀adj
      have hf₁_bf : (w₀, d₀) ∈ boundaryFaces D :=
        (mem_boundaryFaces D _).mpr ⟨hw₀D, hd₀_eq ▸ Finset.notMem_erase m C⟩
      have hb_ne_m : b ≠ m := fun h ↦ hb_notK (h ▸ hmK)
      have hf₂_bf : (b, d_out.neg) ∈ boundaryFaces D :=
        (mem_boundaryFaces D _).mpr ⟨Finset.mem_erase.mpr ⟨hb_ne_m, hbC⟩,
          fun h ↦ he_notC (he_eq_b ▸ Finset.mem_of_mem_erase h)⟩
      have hsame_D : SameEmptyComp D m e_bridge := by
        have hdm_notC : d_m.step m ∉ C := ((sameEmptyComp_iff C _ _).mp hsame_m).2.1
        have h1 : SameEmptyComp D m (d_m.step m) :=
          SameEmptyComp.of_adj (Finset.notMem_erase m C)
            (fun h ↦ hdm_notC (Finset.mem_of_mem_erase h)) (adjacent_step d_m m)
        have h2 : SameEmptyComp D (d_m.step m) e_bridge := by
          obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff C _ _).mp hsame_m.symm
          exact (sameEmptyComp_iff D _ _).mpr ⟨fun h ↦ hdm_notC (Finset.mem_of_mem_erase h),
            fun h ↦ he_notC (Finset.mem_of_mem_erase h),
            rtg_mono (fun p q hpq ↦ by
              obtain ⟨hp, hq, hadj⟩ := (emptyAdj_iff C p q).mp hpq
              exact (emptyAdj_iff D p q).mpr ⟨fun h ↦ hp (Finset.mem_of_mem_erase h),
                fun h ↦ hq (Finset.mem_of_mem_erase h), hadj⟩) hrt⟩
        exact h1.trans h2
      have hnotOut_D : ∀ e, SameEmptyComp D m e → ¬ Out e := by
        intro e he hOut_e
        obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff D m e).mp he
        suffices hgen : ∀ p, Relation.ReflTransGen (EmptyAdj D) m p → Out p → False by
          exact hgen e hrt hOut_e
        intro p hmp
        induction hmp with
        | refl => intro hOut_m; exact hOut_notMem m hOut_m hmC
        | @tail r s _ hs_step ih' =>
          intro hOut_s
          obtain ⟨hrD, _, hadj⟩ := (emptyAdj_iff D r s).mp hs_step
          by_cases hrm : r = m
          · obtain ⟨dr, hdr⟩ := (adjacent_iff_exists_dir m s).mp (hrm ▸ hadj)
            exact hK_disj m hmK dr (hdr ▸ hOut_s)
          · have hr_notC : r ∉ C := fun h ↦ hrD (Finset.mem_erase.mpr ⟨hrm, h⟩)
            have hs_notC : s ∉ C := hOut_notMem s hOut_s
            exact ih' (hOut_closed s r hOut_s ((emptyAdj_iff C s r).mpr ⟨hs_notC, hr_notC,
              hadj.symm⟩))
      have hsub_avail : ∀ f ∈ boundaryFaces D, SameEmptyComp D m (f.2.step f.1) →
          f.2.step f.1 ≠ m → f ∈ availFaces C Out := by
        intro f hfD hsf hne_m
        have hf_bfC : f ∈ boundaryFaces C := by
          rw [mem_boundaryFaces] at hfD ⊢
          exact ⟨Finset.mem_of_mem_erase hfD.1,
            fun h ↦ hfD.2 (Finset.mem_erase.mpr ⟨hne_m, h⟩)⟩
        exact mem_availFaces_iff.mpr ⟨hf_bfC, hnotOut_D _ hsf⟩
      obtain ⟨trace, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ :=
        trace_of_faceAdj_from_cell hD hf₁_bf hf₂_bf hd₀_eq.symm (he_eq_b.symm ▸ hsame_D) hsub_avail
      rw [hCD] at ht_head
      rw [he_eq_b] at ht_last
      refine ⟨insert e_bridge D, trace, ht_val, ht_head, ht_last, ht_moves,
        hfree_u C m hm_na hmK Finset.sdiff_subset hOut_notMem he_notC, fun X hX ↦ ?_⟩
      rcases ht_mem X hX with rfl | ⟨f, hf_av, rfl⟩
      · rw [hCD]; exact ⟨Finset.sdiff_subset, hOut_notMem⟩
      · constructor
        · intro z hz
          have hzm : z ≠ m := fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hmK)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzm, (Finset.mem_sdiff.mp hz).1⟩)
        · intro e heOut heX
          rcases Finset.mem_insert.mp heX with rfl | heD
          · exact (mem_availFaces_iff.mp hf_av).2 heOut
          · exact hOut_notMem e heOut (Finset.mem_of_mem_erase heD)
    · -- RECURSIVE CASE
      push Not at hbase
      let Out' : Cell → Prop := fun e ↦ Out e ∨ SameEmptyComp C e_bridge e
      have hOut'_notMem : ∀ e, Out' e → e ∉ C := by
        intro e he; rcases he with h | h
        · exact hOut_notMem e h
        · exact ((sameEmptyComp_iff C _ _).mp h).2.1
      have hOut'_closed : ∀ p q, Out' p → EmptyAdj C p q → Out' q := by
        intro p q hp hpq
        rcases hp with h | h
        · exact Or.inl (hOut_closed p q h hpq)
        · obtain ⟨hpC, hqC, hadj⟩ := (emptyAdj_iff C p q).mp hpq
          exact Or.inr (h.trans (SameEmptyComp.of_adj hpC hqC hadj))
      have hK_art_Out' : ∀ w ∈ K, (∃ d : Dir, Out' (d.step w)) → ¬ IsNonarticulate C w := by
        intro w hw ⟨d, hd⟩ hna
        rcases hd with h1 | h2
        · exact hK_disj w hw d h1
        · exact hbase w hw hna d h2
      have hseed : ∃ v₀ ∈ C, ∃ x₀ ∈ C.erase v₀,
          compOf (C.erase v₀) x₀ ⊆ K ∧ ∃ w ∈ compOf (C.erase v₀) x₀, ∃ d : Dir, Out' (d.step w) :=
        ⟨u, huC, x, hx_er, Finset.Subset.rfl, a, haK, d_b, Or.inr (SameEmptyComp.refl he_notC)⟩
      obtain ⟨u₁, d₁, x₁, hu₁K, hOut'_u₁, hx₁_er, hK₁_sub, hK₁_disj, _, hA₁_conn, _, _⟩ :=
        exists_minimal_leaf_cut hC hOut'_notMem hOut'_closed
          (fun z hz ↦ Finset.mem_of_mem_erase (compOf_subset _ _ hz)) hK_art_Out' hseed
      set K₁ := compOf (C.erase u₁) x₁
      have hsame_u₁ : SameEmptyComp C e_bridge (d₁.step u₁) :=
        hOut'_u₁.resolve_left (hK_disj u₁ hu₁K d₁)
      have hK₁_lt : K₁.card ≤ n := by
        have hlt : K₁.card < K.card :=
          lt_of_le_of_lt (Finset.card_le_card hK₁_sub) (Finset.card_erase_lt_of_mem hu₁K)
        omega
      have hu₁C : u₁ ∈ C := Finset.mem_of_mem_erase (compOf_subset _ _ hu₁K)
      obtain ⟨C₁, trace₁, ht₁_val, ht₁_head, ht₁_last, ht₁_moves, hu₁_na, ht₁_inv⟩ :=
        ih C Out' u₁ x₁ d₁ hC hOut'_notMem hOut'_closed hu₁C hOut'_u₁ hx₁_er hK₁_lt hK₁_disj
          hA₁_conn
      have hC₁_mem : C₁ ∈ trace₁ := List.mem_of_getLast? ht₁_last
      have hC₁_inv := ht₁_inv C₁ hC₁_mem
      have hCK₁_sub_C₁ : C \ K₁ ⊆ C₁ := hC₁_inv.1
      have hOut'_notC₁ : ∀ e, Out' e → e ∉ C₁ := hC₁_inv.2
      have hCK_sub_C₁ : C \ K ⊆ C₁ := fun z hz ↦
        hCK₁_sub_C₁ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
          fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_of_mem_erase (hK₁_sub h))⟩)
      have hsame_C₁ : ∀ e, SameEmptyComp C e_bridge e → SameEmptyComp C₁ e_bridge e := by
        intro e he
        obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff C _ _).mp he
        have he_notC₁ : e ∉ C₁ := hOut'_notC₁ e (Or.inr he)
        have hbr_notC₁ : e_bridge ∉ C₁ := hOut'_notC₁ e_bridge (Or.inr (SameEmptyComp.refl he_notC))
        refine (sameEmptyComp_iff C₁ _ _).mpr ⟨hbr_notC₁, he_notC₁, ?_⟩
        suffices hlift : ∀ p, Relation.ReflTransGen (EmptyAdj C) e_bridge p →
            Relation.ReflTransGen (EmptyAdj C₁) e_bridge p by
          exact hlift e hrt
        intro p hp
        induction hp with
        | refl => exact .refl
        | @tail r s hrs hs_step ih' =>
          obtain ⟨hrC, hsC, hadj⟩ := (emptyAdj_iff C r s).mp hs_step
          have hrH : SameEmptyComp C e_bridge r :=
            (sameEmptyComp_iff C _ _).mpr ⟨he_notC, hrC, hrs⟩
          have hsH : SameEmptyComp C e_bridge s :=
            hrH.trans (SameEmptyComp.of_adj hrC hsC hadj)
          exact ih'.tail ((emptyAdj_iff C₁ r s).mpr
            ⟨hOut'_notC₁ r (Or.inr hrH), hOut'_notC₁ s (Or.inr hsH), hadj⟩)
      have hH_back : ∀ e, SameEmptyComp C₁ e_bridge e → SameEmptyComp C e_bridge e := by
        intro e he
        obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff C₁ _ _).mp he
        suffices hgen : ∀ p, Relation.ReflTransGen (EmptyAdj C₁) e_bridge p →
            SameEmptyComp C e_bridge p by
          exact hgen e hrt
        intro p hp
        induction hp with
        | refl => exact SameEmptyComp.refl he_notC
        | @tail r s _ hs_step ih' =>
          obtain ⟨_, hsC₁, hadj⟩ := (emptyAdj_iff C₁ r s).mp hs_step
          have hs_notC : s ∉ C := by
            intro hsC
            by_cases hsK₁ : s ∈ K₁
            · obtain ⟨ds, hds⟩ := (adjacent_iff_exists_dir s r).mp hadj.symm
              exact hK₁_disj s hsK₁ ds (Or.inr (hds ▸ ih'))
            · exact hsC₁ (hCK₁_sub_C₁ (Finset.mem_sdiff.mpr ⟨hsC, hsK₁⟩))
          exact ih'.trans (SameEmptyComp.of_adj ((sameEmptyComp_iff C _ _).mp ih').2.1 hs_notC hadj)
      have hOA₁ := ortho_attachment hC hOut'_notMem hOut'_closed hu₁C hOut'_u₁ hx₁_er hK₁_disj
      obtain ⟨d_b1, hb₁A₁⟩ := exists_neighbor_in_sdiff hC hu₁C hA₁_conn.nonempty
      have hb₁C : d_b1.step u₁ ∈ C := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb₁A₁).1
      have hb₁_notK₁ : d_b1.step u₁ ∉ K₁ := (Finset.mem_sdiff.mp hb₁A₁).2
      have hperp₁ : d₁.Perp d_b1 := (hOA₁.2.2 d_b1 hb₁C hb₁_notK₁).1
      have hb₁C₁ : d_b1.step u₁ ∈ C₁ := hCK₁_sub_C₁ (Finset.mem_sdiff.mpr ⟨hb₁C, hb₁_notK₁⟩)
      have hd₁_notC₁ : d₁.step u₁ ∉ C₁ := hOut'_notC₁ _ (Or.inr hsame_u₁)
      obtain ⟨f_entry, hf_entry_bf, hf_entry_ne, hf_entry_same, hmv_entry⟩ :=
        move_into_cavity_one_step hu₁_na hd₁_notC₁ hb₁C₁ hperp₁
      let T_H : Finset (Cell × Dir) :=
        (boundaryFaces C₁).filter (fun f ↦ SameEmptyComp C₁ e_bridge (f.2.step f.1) ∧ f.1 ≠ u₁)
      have hT_H_iff : ∀ f, f ∈ T_H ↔
          f ∈ boundaryFaces C₁ ∧ SameEmptyComp C₁ e_bridge (f.2.step f.1) ∧ f.1 ≠ u₁ := by
        intro f; simp [T_H]
      have hf_entry_T : f_entry ∈ T_H := (hT_H_iff f_entry).mpr
        ⟨hf_entry_bf, (hsame_C₁ _ hsame_u₁).trans hf_entry_same, hf_entry_ne⟩
      have hb_ne_u₁ : b ≠ u₁ := fun h ↦ hb_notK (h ▸ hu₁K)
      have hb_in_C₁ : b ∈ C₁ := hCK_sub_C₁ (Finset.mem_sdiff.mpr ⟨hbC, hb_notK⟩)
      have hf_target_T : (b, d_out.neg) ∈ T_H := (hT_H_iff _).mpr
        ⟨(mem_boundaryFaces C₁ _).mpr ⟨hb_in_C₁, he_eq_b.symm ▸
            hOut'_notC₁ e_bridge (Or.inr (SameEmptyComp.refl he_notC))⟩,
          he_eq_b.symm ▸ hsame_C₁ e_bridge (SameEmptyComp.refl he_notC), hb_ne_u₁⟩
      have hreach_T := faceAdj_connected_punctured hu₁_na hT_H_iff hf_entry_T hf_target_T
      have hD₁_conn : IsConnected (C₁.erase u₁) := ((isNonarticulate_iff C₁ u₁).mp hu₁_na).2
      obtain ⟨trace₂, ht₂_val, ht₂_head, ht₂_last, ht₂_moves, ht₂_mem⟩ :=
        trace_of_faceAdjOn hD₁_conn hf_entry_T hreach_T
      rw [he_eq_b] at ht₂_last
      obtain ⟨trace₂', ht₂'_val, ht₂'_head, ht₂'_last, ht₂'_moves, ht₂'_mem⟩ :=
        isValidTrace_cons_move hmv_entry ht₂_val ht₂_head ht₂_last
      obtain ⟨trace, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ :=
        isValidTrace_append_overlap ht₁_val ht₂'_val ht₁_head ht₁_last ht₂'_head ht₂'_last
      let S_H : Finset (Cell × Dir) :=
        (boundaryFaces C).filter (fun f ↦ SameEmptyComp C e_bridge (f.2.step f.1))
      have hT_sub_SH : T_H ⊆ S_H.erase (u₁, d₁) := by
        intro f hf
        obtain ⟨hf_bf₁, hf_same₁, hf_ne_u₁⟩ := (hT_H_iff f).mp hf
        have hf_sameC : SameEmptyComp C e_bridge (f.2.step f.1) := hH_back _ hf_same₁
        have hf_e_notC : f.2.step f.1 ∉ C := ((sameEmptyComp_iff C _ _).mp hf_sameC).2.1
        have hf1_in_C : f.1 ∈ C := by
          by_contra hf1_notC
          have hf1_notOut' : ¬ Out' f.1 := fun ho ↦
            hOut'_notC₁ f.1 ho ((mem_boundaryFaces C₁ f).mp hf_bf₁).1
          have hf1_H : SameEmptyComp C e_bridge f.1 :=
            hf_sameC.trans (SameEmptyComp.of_adj hf_e_notC hf1_notC
              (adjacent_step f.2 f.1).symm)
          exact hf1_notOut' (Or.inr hf1_H)
        have hf_bfC : f ∈ boundaryFaces C := (mem_boundaryFaces C f).mpr ⟨hf1_in_C, hf_e_notC⟩
        refine Finset.mem_erase.mpr ⟨fun h ↦ hf_ne_u₁ (congrArg Prod.fst h),
          Finset.mem_filter.mpr ⟨hf_bfC, hf_sameC⟩⟩
      have hu₁d₁_SH : (u₁, d₁) ∈ S_H := Finset.mem_filter.mpr
        ⟨(mem_boundaryFaces C _).mpr ⟨hu₁C, ((sameEmptyComp_iff C _ _).mp hsame_u₁).2.1⟩, hsame_u₁⟩
      have hT_card : T_H.card ≤ S_H.card - 1 := by
        calc T_H.card ≤ (S_H.erase (u₁, d₁)).card := Finset.card_le_card hT_sub_SH
          _ = S_H.card - 1 := Finset.card_erase_of_mem hu₁d₁_SH
      have hpart_disj : Disjoint (availFaces C Out') S_H := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        exact (mem_availFaces_iff.mp hf1).2 (Or.inr (Finset.mem_filter.mp hf2).2)
      have hpart_sub : availFaces C Out' ∪ S_H ⊆ availFaces C Out := by
        intro f hf
        rcases Finset.mem_union.mp hf with h1 | h2
        · obtain ⟨hbf, hnot⟩ := mem_availFaces_iff.mp h1
          exact mem_availFaces_iff.mpr ⟨hbf, fun ho ↦ hnot (Or.inl ho)⟩
        · have hf_same := (Finset.mem_filter.mp h2).2
          have hf_notOut : ¬ Out (f.2.step f.1) := by
            intro ho
            obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff C _ _).mp hf_same.symm
            have : ∀ p, Relation.ReflTransGen (EmptyAdj C) (f.2.step f.1) p → Out p := by
              intro p hp
              induction hp with
              | refl => exact ho
              | @tail _ _ _ hs ih'' => exact hOut_closed _ _ ih'' hs
            exact he_notOut (this e_bridge hrt)
          exact mem_availFaces_iff.mpr ⟨(Finset.mem_filter.mp h2).1, hf_notOut⟩
      have hsum_le : (availFaces C Out').card + S_H.card ≤ (availFaces C Out).card := by
        calc (availFaces C Out').card + S_H.card
            = (availFaces C Out' ∪ S_H).card := (Finset.card_union_of_disjoint hpart_disj).symm
          _ ≤ (availFaces C Out).card := Finset.card_le_card hpart_sub
      have hpos_SH : 1 ≤ S_H.card := Finset.card_pos.mpr ⟨(u₁, d₁), hu₁d₁_SH⟩
      have hmoves_bound : traceMoves trace ≤ (availFaces C Out).card := by omega
      refine ⟨insert e_bridge (C₁.erase u₁), trace, ht_val, ht_head, ht_last, hmoves_bound,
        hfree_u C₁ u₁ hu₁_na hu₁K hCK_sub_C₁ (fun e ho ↦ hOut'_notC₁ e (Or.inl ho))
          (hOut'_notC₁ e_bridge (Or.inr (SameEmptyComp.refl he_notC))),
        fun X hX ↦ ?_⟩
      rcases ht_mem X hX with hX₁ | hX₂'
      · exact ⟨fun z hz ↦ (ht₁_inv X hX₁).1 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
            fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_of_mem_erase (hK₁_sub h))⟩),
          fun e ho ↦ (ht₁_inv X hX₁).2 e (Or.inl ho)⟩
      · rcases ht₂'_mem X hX₂' with rfl | hX₂
        · exact ⟨hCK_sub_C₁, fun e ho ↦ hOut'_notC₁ e (Or.inl ho)⟩
        · obtain ⟨f, hfT, rfl⟩ := ht₂_mem X hX₂
          have hf_sameC : SameEmptyComp C e_bridge (f.2.step f.1) :=
            hH_back _ ((hT_H_iff f).mp hfT).2.1
          constructor
          · intro z hz
            have hzu₁ : z ≠ u₁ := fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hu₁K)
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu₁, hCK_sub_C₁ hz⟩)
          · intro e ho heX
            rcases Finset.mem_insert.mp heX with rfl | heC₁er
            · obtain ⟨_, _, hrt⟩ := (sameEmptyComp_iff C _ _).mp hf_sameC.symm
              have : ∀ p, Relation.ReflTransGen (EmptyAdj C) (f.2.step f.1) p → Out p := by
                intro p hp
                induction hp with
                | refl => exact ho
                | @tail _ _ _ hs ih'' => exact hOut_closed _ _ ih'' hs
              exact he_notOut (this e_bridge hrt)
            · exact hOut'_notC₁ e (Or.inl ho) (Finset.mem_of_mem_erase heC₁er)

/-- **`LocateAndFree` (`main.tex:305-310`)**: for any connected configuration `C` with `2 ≤ C.card`,
reconfigures `C` in at most `4 * C.card + 2` moves to a configuration `C'` containing a
nonarticulate outer-boundary module `m`, while keeping `InUnboundedComp C` empty throughout the
trace and leaving every outer-boundary module of `C` untouched. -/
theorem locateAndFree {C : Config} (hC : IsConnected C) (hcard : 2 ≤ C.card) :
    ∃ (C' : Config) (trace : List Config) (m : Cell),
      IsValidTrace trace ∧ trace.head? = some C ∧ trace.getLast? = some C' ∧
      traceMoves trace ≤ 4 * C.card + 2 ∧
      IsOuterBoundary C' m ∧ IsNonarticulate C' m ∧
      (∀ X ∈ trace, (∀ w ∈ C, IsOuterBoundary C w → w ∈ X) ∧
        ∀ e, InUnboundedComp C e → e ∉ X) := by
  classical
  by_cases hex : ∃ m ∈ C, IsOuterBoundary C m ∧ IsNonarticulate C m
  · obtain ⟨m, _, hout, hna⟩ := hex
    refine ⟨C, [C], m, isValidTrace_singleton C, rfl, rfl, by simp, hout, hna, fun X hX ↦ ?_⟩
    rw [List.mem_singleton.mp hX]
    exact ⟨fun w hw _ ↦ hw, fun e he ↦ he.notMem⟩
  · push Not at hex
    let Out : Cell → Prop := InUnboundedComp C
    have hOut_notMem : ∀ e, Out e → e ∉ C := fun _ he ↦ he.notMem
    have hOut_closed : ∀ p q, Out p → EmptyAdj C p q → Out q := by
      intro p q hp hpq
      obtain ⟨hpC, hqC, hadj⟩ := (emptyAdj_iff C p q).mp hpq
      exact hp.of_sameEmptyComp (SameEmptyComp.of_adj hpC hqC hadj)
    have hC_art : ∀ w ∈ C, (∃ d : Dir, Out (d.step w)) → ¬ IsNonarticulate C w := by
      intro w hw ⟨d, hd⟩
      exact hex w hw ((isOuterBoundary_iff C w).mpr ⟨hw, d.step w, adjacent_step d w, hd⟩)
    obtain ⟨w₁, w₂, hne, hw₁_out, hw₂_out⟩ := exists_two_outerBoundary_of_two_le hcard
    obtain ⟨hw₁C, _⟩ := (isOuterBoundary_iff C w₁).mp hw₁_out
    obtain ⟨hw₂C, e₂, hadj₂, he₂_out⟩ := (isOuterBoundary_iff C w₂).mp hw₂_out
    obtain ⟨d₂, rfl⟩ := (adjacent_iff_exists_dir w₂ e₂).mp hadj₂
    have hw₂_er : w₂ ∈ C.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, hw₂C⟩
    have hseed : ∃ v₀ ∈ C, ∃ x₀ ∈ C.erase v₀,
        compOf (C.erase v₀) x₀ ⊆ C ∧ ∃ w ∈ compOf (C.erase v₀) x₀, ∃ d : Dir, Out (d.step w) :=
      ⟨w₁, hw₁C, w₂, hw₂_er, fun z hz ↦ Finset.mem_of_mem_erase (compOf_subset _ _ hz),
        w₂, self_mem_compOf hw₂_er, d₂, he₂_out⟩
    obtain ⟨u, d_out, x, huC, hOut_u, hx_er, _, hK_disj, _, hA₀_conn, _, _⟩ :=
      exists_minimal_leaf_cut hC hOut_notMem hOut_closed Finset.Subset.rfl hC_art hseed
    set K := compOf (C.erase u) x
    obtain ⟨C', trace, ht_val, ht_head, ht_last, ht_moves, hu_na, ht_inv⟩ :=
      locateAndFree_aux K.card C Out u x d_out hC hOut_notMem hOut_closed huC hOut_u hx_er
        le_rfl hK_disj hA₀_conn
    have hmoves_le : traceMoves trace ≤ 4 * C.card + 2 :=
      le_trans ht_moves (le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (card_boundaryFaces_le hC))
    have hC'_inv := ht_inv C' (List.mem_of_getLast? ht_last)
    have hu_out_C' : IsOuterBoundary C' u :=
      (isOuterBoundary_iff C' u).mpr
        ⟨((isNonarticulate_iff C' u).mp hu_na).1, d_out.step u, adjacent_step d_out u,
          inUnboundedComp_transfer hC'_inv.2 hOut_u⟩
    refine ⟨C', trace, u, ht_val, ht_head, ht_last, hmoves_le, hu_out_C', hu_na, fun X hX ↦ ?_⟩
    refine ⟨fun w hwC hwOut ↦ (ht_inv X hX).1 (Finset.mem_sdiff.mpr ⟨hwC, fun hwK ↦ ?_⟩),
      (ht_inv X hX).2⟩
    obtain ⟨_, e, hadj, heOut⟩ := (isOuterBoundary_iff C w).mp hwOut
    obtain ⟨dw, rfl⟩ := (adjacent_iff_exists_dir w e).mp hadj
    exact hK_disj w hwK dw heOut

/-- A sequence `ms` of modules is a peelable sequence of outer-boundary musketeers of `C` if each
successive module lies on the outer boundary and is nonarticulate in the remaining configuration
(`main.tex:305-308`). -/
def IsPeelableMusketeers (C : Config) : List Cell → Prop
  | [] => True
  | m :: ms => IsOuterBoundary C m ∧ IsNonarticulate C m ∧ IsPeelableMusketeers (C.erase m) ms

/-- The empty list is trivially a peelable musketeer sequence. -/
theorem isPeelableMusketeers_nil (C : Config) : IsPeelableMusketeers C [] := trivial

/-- Cons characterization of `IsPeelableMusketeers`. -/
theorem isPeelableMusketeers_cons (C : Config) (m : Cell) (ms : List Cell) :
    IsPeelableMusketeers C (m :: ms) ↔
      IsOuterBoundary C m ∧ IsNonarticulate C m ∧ IsPeelableMusketeers (C.erase m) ms := Iff.rfl

/-- Every module in a peelable musketeer sequence belongs to `C`. -/
theorem IsPeelableMusketeers.subset {C : Config} :
    ∀ {ms : List Cell}, IsPeelableMusketeers C ms → ∀ x ∈ ms, x ∈ C
  | [], _, _, h => by simp at h
  | m :: _, ⟨hout, _, hrest⟩, x, hx => by
    rcases List.mem_cons.mp hx with hxm | hms
    · exact hxm ▸ ((isOuterBoundary_iff C m).mp hout).1
    · exact Finset.mem_of_mem_erase (IsPeelableMusketeers.subset hrest x hms)

/-- A peelable musketeer sequence is automatically duplicate-free. -/
theorem IsPeelableMusketeers.nodup {C : Config} :
    ∀ {ms : List Cell}, IsPeelableMusketeers C ms → ms.Nodup
  | [], _ => List.nodup_nil
  | m :: _, ⟨_, _, hrest⟩ => List.nodup_cons.mpr
      ⟨fun hm ↦ (Finset.mem_erase.mp (IsPeelableMusketeers.subset hrest m hm)).1 rfl,
        IsPeelableMusketeers.nodup hrest⟩

/-- Inductive strengthening of Lemma 2 preserving outer-boundary modules and keeping
`InUnboundedComp C` empty throughout the trace. -/
private theorem buildMusketeers_aux :
    ∀ (k : ℕ) (C : Config), IsConnected C → k < C.card →
      ∃ (C' : Config) (trace : List Config) (M : List Cell),
        IsValidTrace trace ∧ trace.head? = some C ∧ trace.getLast? = some C' ∧
        traceMoves trace ≤ 4 * k * C.card + 2 * k ∧
        M.length = k ∧ IsPeelableMusketeers C' M ∧
        (∀ X ∈ trace, (∀ w ∈ C, IsOuterBoundary C w → w ∈ X) ∧
          ∀ e, InUnboundedComp C e → e ∉ X) := by
  intro k
  induction k with
  | zero =>
    intro C _ _
    refine ⟨C, [C], [], isValidTrace_singleton C, rfl, rfl, by simp, rfl, trivial, fun X hX ↦ ?_⟩
    rw [List.mem_singleton.mp hX]
    exact ⟨fun w hw _ ↦ hw, fun e he ↦ he.notMem⟩
  | succ k ih =>
    intro C hC hk
    have hcard2 : 2 ≤ C.card := by omega
    obtain ⟨C₁, trace₁, m₁, ht₁_val, ht₁_head, ht₁_last, ht₁_moves, hm₁_out, hm₁_na, ht₁_inv⟩ :=
      locateAndFree hC hcard2
    have hC₁_mem : C₁ ∈ trace₁ := List.mem_of_getLast? ht₁_last
    have hm₁C₁ : m₁ ∈ C₁ := ((isNonarticulate_iff C₁ m₁).mp hm₁_na).1
    have hB_conn : IsConnected (C₁.erase m₁) := ((isNonarticulate_iff C₁ m₁).mp hm₁_na).2
    obtain ⟨hC₁_card, hC₁_conn⟩ := isValidTrace_card_and_conn ht₁_val ht₁_head hC C₁ hC₁_mem
    set B := C₁.erase m₁
    have hB_card : B.card = C.card - 1 := by rw [Finset.card_erase_of_mem hm₁C₁, hC₁_card]
    have hkB : k < B.card := by omega
    obtain ⟨B', traceB, ms, htB_val, htB_head, htB_last, htB_moves, hms_len, hms_peel, htB_inv⟩ :=
      ih B hB_conn hkB
    have hUnb_C₁_to_B : ∀ e, InUnboundedComp C₁ e → InUnboundedComp B e := fun _ he ↦
      inUnboundedComp_transfer (fun _ hq hqB ↦ hq.notMem (Finset.mem_of_mem_erase hqB)) he
    have hm₁_unbB : InUnboundedComp B m₁ := by
      obtain ⟨_, e₁, hadj₁, he₁_out⟩ := (isOuterBoundary_iff C₁ m₁).mp hm₁_out
      have he₁_unbB : InUnboundedComp B e₁ := hUnb_C₁_to_B e₁ he₁_out
      exact he₁_unbB.of_sameEmptyComp
        (SameEmptyComp.of_adj he₁_unbB.notMem (Finset.notMem_erase m₁ C₁) hadj₁.symm)
    have hex_w₀ : ∃ w₀ ∈ B, Adjacent m₁ w₀ := by
      obtain ⟨y, hyB⟩ := hB_conn.nonempty
      have hyC₁ : y ∈ C₁ := Finset.mem_of_mem_erase hyB
      have hreach := ((isConnected_iff C₁).mp hC₁_conn).2 m₁ hm₁C₁ y hyC₁
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl (Finset.mem_erase.mp hyB).1
      | @head _ q hstep _ =>
        exact ⟨q, Finset.mem_erase.mpr ⟨hstep.2.2.ne.symm, hstep.2.1⟩, hstep.2.2⟩
    obtain ⟨w₀, hw₀B, hm₁w₀⟩ := hex_w₀
    have hw₀_outB : IsOuterBoundary B w₀ :=
      (isOuterBoundary_iff B w₀).mpr ⟨hw₀B, m₁, hm₁w₀.symm, hm₁_unbB⟩
    let trace₂ : List Config := traceB.map (insert m₁)
    have hlift_valid : ∀ L : List Config, IsValidTrace L →
        (∀ X ∈ L, (∀ w ∈ B, IsOuterBoundary B w → w ∈ X) ∧ ∀ e, InUnboundedComp B e → e ∉ X) →
        IsValidTrace (L.map (insert m₁)) := by
      intro L hL hLinv
      induction L with
      | nil => exact absurd rfl hL.nonempty
      | cons X Xs ihL =>
        cases Xs with
        | nil => exact isValidTrace_singleton _
        | cons Y Ys =>
          obtain ⟨hmv, hrest⟩ := isValidTrace_cons_cons.mp hL
          have hXinv := hLinv X List.mem_cons_self
          have hYinv := hLinv Y (List.mem_cons_of_mem X List.mem_cons_self)
          have hmv' : ValidMove (insert m₁ X) (insert m₁ Y) :=
            validMove_insert_static hmv (hXinv.2 m₁ hm₁_unbB) (hYinv.2 m₁ hm₁_unbB)
              (hXinv.1 w₀ hw₀B hw₀_outB) (hYinv.1 w₀ hw₀B hw₀_outB) hm₁w₀
              (fun p hpX hpnotY hadj ↦ by
                by_cases hpB : p ∈ B
                · exact hpnotY (hYinv.1 p hpB ((isOuterBoundary_iff B p).mpr
                    ⟨hpB, m₁, hadj, hm₁_unbB⟩))
                · exact hXinv.2 p (hm₁_unbB.of_sameEmptyComp
                    (SameEmptyComp.of_adj hm₁_unbB.notMem hpB hadj.symm)) hpX)
          exact isValidTrace_cons_cons.mpr
            ⟨hmv', ihL hrest (fun Z hZ ↦ hLinv Z (List.mem_cons_of_mem X hZ))⟩
    have ht₂_val : IsValidTrace trace₂ := hlift_valid traceB htB_val htB_inv
    have ht₂_head : trace₂.head? = some C₁ := by
      simp only [trace₂, List.head?_map, htB_head, Option.map_some, B, Finset.insert_erase hm₁C₁]
    have ht₂_last : trace₂.getLast? = some (insert m₁ B') := by
      simp only [trace₂, List.getLast?_map, htB_last, Option.map_some]
    have ht₂_moves : traceMoves trace₂ = traceMoves traceB := by
      have hmap : ∀ L : List Config, traceMoves (L.map (insert m₁)) = traceMoves L := by
        intro L; induction L with
        | nil => simp only [List.map_nil]
        | cons a as ih =>
          cases as with
          | nil => simp
          | cons b bs =>
            simp only [List.map_cons] at ih
            simp only [List.map_cons, traceMoves_cons_cons, ih]
      exact hmap traceB
    obtain ⟨trace, ht_val, ht_head, ht_last, ht_moves, ht_mem⟩ :=
      isValidTrace_append_overlap ht₁_val ht₂_val ht₁_head ht₁_last ht₂_head ht₂_last
    set C' := insert m₁ B'
    have hB'_inv := htB_inv B' (List.mem_of_getLast? htB_last)
    have hC'_er : C'.erase m₁ = B' := Finset.erase_insert (hB'_inv.2 m₁ hm₁_unbB)
    have hB'_conn : IsConnected B' :=
      (isValidTrace_card_and_conn htB_val htB_head hB_conn B' (List.mem_of_getLast? htB_last)).2
    have hm₁_na_C' : IsNonarticulate C' m₁ :=
      (isNonarticulate_iff C' m₁).mpr ⟨Finset.mem_insert_self m₁ B', hC'_er ▸ hB'_conn⟩
    have hm₁_out_C' : IsOuterBoundary C' m₁ := by
      obtain ⟨_, e₁, hadj₁, he₁_outC₁⟩ := (isOuterBoundary_iff C₁ m₁).mp hm₁_out
      have hdisj_C' : ∀ q, InUnboundedComp C₁ q → q ∉ C' := fun q hq hqC' ↦
        (Finset.mem_insert.mp hqC').elim (fun h ↦ (h ▸ hq).notMem hm₁C₁)
          (hB'_inv.2 q (hUnb_C₁_to_B q hq))
      exact (isOuterBoundary_iff C' m₁).mpr
        ⟨Finset.mem_insert_self m₁ B', e₁, hadj₁, inUnboundedComp_transfer hdisj_C' he₁_outC₁⟩
    have hUnb_C_to_C₁ : ∀ e, InUnboundedComp C e → InUnboundedComp C₁ e :=
      fun _ he ↦ inUnboundedComp_transfer (ht₁_inv C₁ hC₁_mem).2 he
    have hmoves_bound : traceMoves trace ≤ 4 * (k + 1) * C.card + 2 * (k + 1) := by
      have hle_mul := Nat.mul_le_mul_left (4 * k) (show B.card ≤ C.card by omega)
      have hexpand : 4 * (k + 1) * C.card = 4 * k * C.card + 4 * C.card := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    refine ⟨C', trace, m₁ :: ms, ht_val, ht_head, ht_last, hmoves_bound,
      by simp [hms_len], ⟨hm₁_out_C', hm₁_na_C', hC'_er ▸ hms_peel⟩, fun X hX ↦ ?_⟩
    rcases ht_mem X hX with hX₁ | hX₂
    · exact ht₁_inv X hX₁
    · obtain ⟨Y, hYB, rfl⟩ := List.mem_map.mp hX₂
      have hYinv := htB_inv Y hYB
      constructor
      · intro w hwC hwOut
        by_cases hwm₁ : w = m₁
        · exact hwm₁ ▸ Finset.mem_insert_self m₁ Y
        · have hwC₁ : w ∈ C₁ := (ht₁_inv C₁ hC₁_mem).1 w hwC hwOut
          have hwB : w ∈ B := Finset.mem_erase.mpr ⟨hwm₁, hwC₁⟩
          obtain ⟨_, e, hadj, heOut⟩ := (isOuterBoundary_iff C w).mp hwOut
          have hw_outB : IsOuterBoundary B w := (isOuterBoundary_iff B w).mpr
            ⟨hwB, e, hadj, hUnb_C₁_to_B e (hUnb_C_to_C₁ e heOut)⟩
          exact Finset.mem_insert_of_mem (hYinv.1 w hwB hw_outB)
      · intro e heOut heX
        rcases Finset.mem_insert.mp heX with heq | heY
        · exact (ht₁_inv C₁ hC₁_mem).2 m₁ (heq ▸ heOut) hm₁C₁
        · exact hYinv.2 e (hUnb_C₁_to_B e (hUnb_C_to_C₁ e heOut)) heY

/-- **Lemma 2 (`lem:buildMusketeers`, `main.tex:298-313`)**:
For any connected configuration `C` and any `k < C.card`, a peelable sequence of `k` musketeer
modules can be exposed on the outer boundary of `C` in at most `4 * k * C.card + 2 * k` moves,
keeping every intermediate configuration strictly inside the bounding box of `C`
(`InPlaceTrace C C' 0 trace`). -/
theorem lem_buildMusketeers {C : Config} (hC : IsConnected C) {k : ℕ} (hk : k < C.card) :
    ∃ (C' : Config) (trace : List Config) (M : List Cell),
      IsValidTrace trace ∧ trace.head? = some C ∧ trace.getLast? = some C' ∧
      traceMoves trace ≤ 4 * k * C.card + 2 * k ∧
      InPlaceTrace C C' 0 trace ∧
      M.length = k ∧ M.Nodup ∧ IsPeelableMusketeers C' M := by
  obtain ⟨C', trace, M, ht_val, ht_head, ht_last, ht_moves, hMlen, hMpeel, ht_inv⟩ :=
    buildMusketeers_aux k C hC hk
  have hinplace : InPlaceTrace C C' 0 trace := by
    apply inPlaceTrace_zero_of_inBBox
    intro X hX c hcX
    have hc_inC : InBBox C c := by
      by_contra hnot
      exact (ht_inv X hX).2 c (inUnboundedComp_of_not_inBBox hnot) hcX
    exact hc_inC.mono Finset.subset_union_left
  exact ⟨C', trace, M, ht_val, ht_head, ht_last, ht_moves, hinplace, hMlen, hMpeel.nodup, hMpeel⟩

/-- Concrete non-vacuity witness for **Lemma 2 (`lem_buildMusketeers`)** on a 7-module connected
configuration with `k = 6` musketeers (`main.tex:284`). -/
theorem lem_buildMusketeers_witness :
    let C₇ : Config := {(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0)}
    IsConnected C₇ ∧ 6 < C₇.card ∧
    ∃ (C' : Config) (trace : List Config) (M : List Cell),
      IsValidTrace trace ∧ trace.head? = some C₇ ∧ trace.getLast? = some C' ∧
      traceMoves trace ≤ 4 * 6 * C₇.card + 2 * 6 ∧
      InPlaceTrace C₇ C' 0 trace ∧
      M.length = 6 ∧ M.Nodup ∧ IsPeelableMusketeers C' M := by
  intro C₇
  have hstep : ∀ x : ℤ, Adjacent (x, 0, 0) (x + 1, 0, 0) :=
    fun x ↦ by simpa using adjacent_step .posX (x, 0, 0)
  have hconn : IsConnected C₇ := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (1, 0, 0)) (by simp) (by simpa using hstep 0)
    have h2 := h1.insert_of_adj (a := (1, 0, 0)) (b := (2, 0, 0)) (by simp) (by simpa using hstep 1)
    have h3 := h2.insert_of_adj (a := (2, 0, 0)) (b := (3, 0, 0)) (by simp) (by simpa using hstep 2)
    have h4 := h3.insert_of_adj (a := (3, 0, 0)) (b := (4, 0, 0)) (by simp) (by simpa using hstep 3)
    have h5 := h4.insert_of_adj (a := (4, 0, 0)) (b := (5, 0, 0)) (by simp) (by simpa using hstep 4)
    have h6 := h5.insert_of_adj (a := (5, 0, 0)) (b := (6, 0, 0)) (by simp) (by simpa using hstep 5)
    have heq : C₇ =
        {(6, 0, 0), (5, 0, 0), (4, 0, 0), (3, 0, 0), (2, 0, 0), (1, 0, 0), (0, 0, 0)} := by decide
    exact heq ▸ h6
  have hlt : 6 < C₇.card := by decide
  exact ⟨hconn, hlt, lem_buildMusketeers hconn hlt⟩

end Papers.arxiv_2507_04170
