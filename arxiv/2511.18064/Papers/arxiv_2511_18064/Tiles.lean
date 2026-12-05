module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Finite Tiles and Følner Ratios in Discrete Commutative Groups

This module formalizes the group-theoretic tiling, small-doubling, and disjoint-translation lemmas
of Sz. Gy. Révész and I. Z. Ruzsa, *Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 445–449, 688–691, 1003–1012, 1112–1131, and 1148–1151):

* **Definition 9.8** (`IsTile` / `IsTileWith`): a finite nonempty set `Y ⋐ G` is a *tile* if there
  exists `Z ⊆ G` such that `Y + Z = G` and the translates `Y + z` (`z ∈ Z`) are pairwise disjoint.
* **Lemma 10.4** (`\label{joparketta}`, `exists_tile_card_add_div_lt`): for every finite `B ⋐ G`
  and `ε > 0`, there is a tile `Y` such that `|B + Y| / |Y| < 1 + ε`.
* **Lemma 4.4** (`\label{aligno}`, `exists_finset_card_add_div_lt`): for every finite `B ⊆ G` and
  `ε > 0`, there is a finite nonempty `C ⊆ G` such that `|B + C| / |C| < 1 + ε`.
* **Lemma 9.9** (`exists_tile_card_gt`): in an infinite commutative group `G`, there are
  arbitrarily large finite tiles.
* **Transfinite disjoint translates** (`exists_disjoint_translates_of_finset_family`, lines
  688–691 and 1148–1151): given any family `ℬ` of finite subsets of an infinite group `G` and a
  finite set `K`, there exist shifts `t : ℬ → G` such that the sets `(B + K) + {t(B)}` (`B ∈ ℬ`)
  are pairwise disjoint.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter Cardinal
open scoped Pointwise Topology

variable {G : Type*} [AddCommGroup G]

/-! ### Definition 9.8: Finite tiles in commutative groups -/

/-- `IsTileWith Y Z` means `Y` is a nonempty finite subset of `G` and `Z ⊆ G` is a set of
translations such that `Y + Z = G` and the sets `Y + {z}` (`z ∈ Z`) are pairwise disjoint
(`banach-ruzsa-v4.tex` lines 1003–1006). -/
structure IsTileWith (Y : Finset G) (Z : Set G) : Prop where
  nonempty : Y.Nonempty
  cover : ∀ x : G, ∃ y ∈ Y, ∃ z ∈ Z, y + z = x
  unique : ∀ ⦃y₁ y₂ : G⦄, y₁ ∈ Y → y₂ ∈ Y → ∀ ⦃z₁ z₂ : G⦄, z₁ ∈ Z → z₂ ∈ Z →
    y₁ + z₁ = y₂ + z₂ → y₁ = y₂ ∧ z₁ = z₂

/-- **Definition 9.8** (`banach-ruzsa-v4.tex` lines 1003–1006):
A finite nonempty set `Y ⋐ G` is a *tile* if there is a `Z ⊆ G` such that `Y + Z = G` and the
translates `Y + z` (`z ∈ Z`) are pairwise disjoint. -/
def IsTile (Y : Finset G) : Prop :=
  ∃ Z : Set G, IsTileWith Y Z

theorem isTile_def (Y : Finset G) : IsTile Y = ∃ Z : Set G, IsTileWith Y Z := by
  rfl

@[simp]
theorem isTile_iff {Y : Finset G} : IsTile Y ↔ ∃ Z : Set G, IsTileWith Y Z := Iff.rfl

theorem IsTileWith.isTile {Y : Finset G} {Z : Set G} (h : IsTileWith Y Z) : IsTile Y :=
  ⟨Z, h⟩

theorem IsTile.nonempty {Y : Finset G} (h : IsTile Y) : Y.Nonempty := by
  obtain ⟨Z, hZ⟩ := h
  exact hZ.nonempty

theorem IsTile.card_pos {Y : Finset G} (h : IsTile Y) : 0 < Y.card :=
  h.nonempty.card_pos

/-- Under `IsTileWith Y Z`, every `x : G` has a unique tile center `tileCenter h x ∈ Z` such that
`x - tileCenter h x ∈ Y`. -/
def IsTileWith.tileCenter {Y : Finset G} {Z : Set G} (h : IsTileWith Y Z) (x : G) : G :=
  Classical.choose (Classical.choose_spec (h.cover x)).2

theorem IsTileWith.tileCenter_mem {Y : Finset G} {Z : Set G} (h : IsTileWith Y Z) (x : G) :
    h.tileCenter x ∈ Z :=
  (Classical.choose_spec (Classical.choose_spec (h.cover x)).2).1

theorem IsTileWith.sub_tileCenter_mem {Y : Finset G} {Z : Set G} (h : IsTileWith Y Z) (x : G) :
    x - h.tileCenter x ∈ Y := by
  have hy := (Classical.choose_spec (h.cover x)).1
  have hz := (Classical.choose_spec (Classical.choose_spec (h.cover x)).2).2
  change Classical.choose (h.cover x) + h.tileCenter x = x at hz
  have heq : x - h.tileCenter x = Classical.choose (h.cover x) :=
    (eq_sub_of_add_eq hz).symm
  rwa [heq]

theorem IsTileWith.tileCenter_eq_iff {Y : Finset G} {Z : Set G} (h : IsTileWith Y Z)
    {x z : G} (hz : z ∈ Z) :
    h.tileCenter x = z ↔ x - z ∈ Y := by
  constructor
  · rintro rfl
    exact h.sub_tileCenter_mem x
  · intro hxz
    have h1 : (x - h.tileCenter x) + h.tileCenter x = (x - z) + z := by abel
    exact (h.unique (h.sub_tileCenter_mem x) hxz (h.tileCenter_mem x) hz h1).2

/-- Lifting a tile `Y_H` of an additive subgroup `H ≤ G` to a tile of `G` via coset
representatives (`banach-ruzsa-v4.tex` lines 1129–1130). -/
theorem IsTileWith.lift_subgroup {H : AddSubgroup G} {Y : Finset H} {Z : Set H}
    (h : IsTileWith Y Z) :
    ∃ Z_G : Set G, IsTileWith (Y.map (Function.Embedding.subtype (· ∈ H))) Z_G := by
  classical
  let R : Set G := Set.range (fun q : G ⧸ H ↦ Quotient.out q)
  let Z_G : Set G := {g : G | ∃ z ∈ Z, ∃ r ∈ R, (z : G) + r = g}
  refine ⟨Z_G, ?_, ?_, ?_⟩
  · exact h.nonempty.map
  · intro x
    let q : G ⧸ H := QuotientAddGroup.mk x
    let r : G := Quotient.out q
    have hrR : r ∈ R := ⟨q, rfl⟩
    have hxr : x - r ∈ H := by
      have hmk : QuotientAddGroup.mk r = QuotientAddGroup.mk x := Quotient.out_eq q
      have hr : -r + x ∈ H := QuotientAddGroup.eq.mp hmk
      have heq : x - r = -r + x := by abel
      rwa [heq]
    obtain ⟨y, hyY, z, hzZ, hyz⟩ := h.cover ⟨x - r, hxr⟩
    refine ⟨(y : G), Finset.mem_map.mpr ⟨y, hyY, rfl⟩, (z : G) + r, ⟨z, hzZ, r, hrR, rfl⟩, ?_⟩
    have hyzG : (y : G) + (z : G) = x - r := congr_arg Subtype.val hyz
    calc
      (y : G) + ((z : G) + r) = ((y : G) + (z : G)) + r := by abel
      _ = (x - r) + r := by rw [hyzG]
      _ = x := sub_add_cancel x r
  · rintro _ _ hy₁ hy₂ _ _ ⟨z₁, hz₁, r₁, ⟨q₁, rfl⟩, rfl⟩ ⟨z₂, hz₂, r₂, ⟨q₂, rfl⟩, rfl⟩ heq
    obtain ⟨y₁, hy₁Y, rfl⟩ := Finset.mem_map.mp hy₁
    obtain ⟨y₂, hy₂Y, rfl⟩ := Finset.mem_map.mp hy₂
    change (y₁ : G) + ((z₁ : G) + Quotient.out q₁) =
      (y₂ : G) + ((z₂ : G) + Quotient.out q₂) at heq
    have hq : q₁ = q₂ := by
      have hdiff : Quotient.out q₁ - Quotient.out q₂ ∈ H := by
        have hval : Quotient.out q₁ - Quotient.out q₂ = ((y₂ + z₂ - (y₁ + z₁) : H) : G) := by
          push_cast
          calc
            Quotient.out q₁ - Quotient.out q₂
                = ((y₁ : G) + ((z₁ : G) + Quotient.out q₁)) -
                    ((y₁ : G) + (z₁ : G)) - Quotient.out q₂ := by abel
            _ = ((y₂ : G) + ((z₂ : G) + Quotient.out q₂)) -
                  ((y₁ : G) + (z₁ : G)) - Quotient.out q₂ := by rw [heq]
            _ = (y₂ : G) + (z₂ : G) - ((y₁ : G) + (z₁ : G)) := by abel
        rw [hval]
        exact SetLike.coe_mem _
      have hmk : (QuotientAddGroup.mk (Quotient.out q₁) : G ⧸ H) =
          QuotientAddGroup.mk (Quotient.out q₂) := by
        rw [QuotientAddGroup.eq]
        have : -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) := by abel
        rw [this]
        exact H.neg_mem hdiff
      rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at hmk
    subst hq
    have hyz : y₁ + z₁ = y₂ + z₂ := by
      ext
      push_cast
      have heq' : ((y₁ : G) + (z₁ : G)) + Quotient.out q₁ =
          ((y₂ : G) + (z₂ : G)) + Quotient.out q₁ := by
        calc
          ((y₁ : G) + (z₁ : G)) + Quotient.out q₁
              = (y₁ : G) + ((z₁ : G) + Quotient.out q₁) := by abel
          _ = (y₂ : G) + ((z₂ : G) + Quotient.out q₁) := heq
          _ = ((y₂ : G) + (z₂ : G)) + Quotient.out q₁ := by abel
      exact add_right_cancel heq'
    obtain ⟨rfl, rfl⟩ := h.unique hy₁Y hy₂Y hz₁ hz₂ hyz
    exact ⟨rfl, rfl⟩

/-- Transporting a tile along an additive equivalence `φ : H ≃+ H'` (`banach-ruzsa-v4.tex`
line 1127). -/
theorem IsTileWith.comap_addEquiv {H H' : Type*} [AddCommGroup H] [AddCommGroup H']
    (φ : H ≃+ H') {Y' : Finset H'} {Z' : Set H'} (h : IsTileWith Y' Z') :
    IsTileWith (Y'.map φ.symm.toEquiv.toEmbedding) (φ.symm '' Z') where
  nonempty := h.nonempty.map
  cover := fun x ↦ by
    obtain ⟨y', hy', z', hz', hyz'⟩ := h.cover (φ x)
    refine ⟨φ.symm y', Finset.mem_map.mpr ⟨y', hy', rfl⟩, φ.symm z', ⟨z', hz', rfl⟩, ?_⟩
    rw [← map_add, hyz', φ.symm_apply_apply]
  unique := by
    rintro _ _ hy₁ hy₂ _ _ ⟨z₁', hz₁', rfl⟩ ⟨z₂', hz₂', rfl⟩ heq
    obtain ⟨y₁', hy₁', rfl⟩ := Finset.mem_map.mp hy₁
    obtain ⟨y₂', hy₂', rfl⟩ := Finset.mem_map.mp hy₂
    have heq' : y₁' + z₁' = y₂' + z₂' := by
      simpa [map_add] using congr_arg φ heq
    obtain ⟨rfl, rfl⟩ := h.unique hy₁' hy₂' hz₁' hz₂' heq'
    exact ⟨rfl, rfl⟩

/-! ### Tiling `(Fin d → ℤ) × F` by boxes `[0, n)^d × F` -/

/-- Box tile `Y' = [0, n)^d × F` in `(Fin d → ℤ) × F` (`banach-ruzsa-v4.tex` line 1122). -/
private def boxTile (d : ℕ) (F : Type*) [Fintype F] (n : ℕ) : Finset ((Fin d → ℤ) × F) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (n : ℤ)) ×ˢ Finset.univ

private theorem card_boxTile (d : ℕ) (F : Type*) [Fintype F] (n : ℕ) :
    (boxTile d F n).card = n ^ d * Fintype.card F := by
  simp [boxTile]

private theorem isTileWith_boxTile (d : ℕ) (F : Type*) [AddCommGroup F] [Fintype F]
    {n : ℕ} (hn : 0 < n) :
    IsTileWith (boxTile d F n)
      {z : (Fin d → ℤ) × F | (∀ i : Fin d, (n : ℤ) ∣ z.1 i) ∧ z.2 = 0} := by
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(0, 0), ?_⟩
    simp only [boxTile, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico,
      Pi.zero_apply, le_refl, hnZ, and_self, implies_true, Finset.mem_univ]
  · rintro ⟨v, f⟩
    refine ⟨(fun i ↦ v i % (n : ℤ), f), ?_, (fun i ↦ (n : ℤ) * (v i / (n : ℤ)), 0), ?_, ?_⟩
    · simp only [boxTile, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico,
        Finset.mem_univ, and_true]
      intro i
      exact ⟨Int.emod_nonneg (v i) (ne_of_gt hnZ), Int.emod_lt_of_pos (v i) hnZ⟩
    · exact ⟨fun i ↦ dvd_mul_right _ _, rfl⟩
    · ext i
      · exact Int.emod_add_mul_ediv (v i) (n : ℤ)
      · simp
  · rintro ⟨y₁, f₁⟩ ⟨y₂, f₂⟩ hy₁ hy₂ ⟨z₁, g₁⟩ ⟨z₂, g₂⟩ ⟨hz₁, rfl⟩ ⟨hz₂, rfl⟩ heq
    simp only [boxTile, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico,
      Finset.mem_univ, and_true] at hy₁ hy₂
    dsimp at hz₁ hz₂
    have hf : f₁ = f₂ := by
      have := congr_arg Prod.snd heq
      simpa using this
    subst hf
    have hy : y₁ = y₂ := by
      ext i
      have hi : y₁ i + z₁ i = y₂ i + z₂ i := congr_fun (congr_arg Prod.fst heq) i
      obtain ⟨k₁, hk₁⟩ := hz₁ i
      obtain ⟨k₂, hk₂⟩ := hz₂ i
      have hmod : (y₁ i + z₁ i) % (n : ℤ) = (y₂ i + z₂ i) % (n : ℤ) := congr_arg (· % (n : ℤ)) hi
      rw [hk₁, hk₂, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (hy₁ i).1 (hy₁ i).2, Int.emod_eq_of_lt (hy₂ i).1 (hy₂ i).2] at hmod
      exact hmod
    subst hy
    have hz : z₁ = z₂ := by
      ext i
      have hi : y₁ i + z₁ i = y₁ i + z₂ i := congr_fun (congr_arg Prod.fst heq) i
      linarith
    subst hz
    exact ⟨rfl, rfl⟩

/-- **Lemma 10.4** (`\label{joparketta}`, `banach-ruzsa-v4.tex` lines 1112–1131):
For every finite `B ⊆ G` and `ε > 0`, there is a tile `Y` of `G` such that
`|B + Y| / |Y| < 1 + ε`. -/
theorem exists_tile_card_add_div_lt [DecidableEq G] (B : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Finset G, IsTile Y ∧ ((B + Y).card : ℝ) / (Y.card : ℝ) < 1 + ε := by
  classical
  -- Let H be the subgroup generated by B.
  let H : AddSubgroup G := AddSubgroup.closure (B : Set G)
  let B_H : Finset H := B.attach.map
    ⟨fun x ↦ ⟨x.1, AddSubgroup.subset_closure x.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hB_map : B_H.map (Function.Embedding.subtype (· ∈ H)) = B := by
    ext x
    simp only [B_H, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ⟨b, rfl⟩, rfl⟩
      exact b.2
    · intro hx
      exact ⟨⟨x, AddSubgroup.subset_closure hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hH_fg : AddGroup.FG H := by
    refine AddGroup.fg_iff.mpr ⟨(B_H : Set H), eq_top_iff.mpr fun x _ ↦ ?_, B_H.finite_toSet⟩
    let K : AddSubgroup G := (AddSubgroup.closure (B_H : Set H)).map H.subtype
    have hBK : (B : Set G) ⊆ K := by
      intro b hb
      have hbH : (⟨b, AddSubgroup.subset_closure hb⟩ : H) ∈ B_H :=
        Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
      exact ⟨⟨b, AddSubgroup.subset_closure hb⟩, AddSubgroup.subset_closure hbH, rfl⟩
    have hHK : H ≤ K := (AddSubgroup.closure_le K).mpr hBK
    obtain ⟨y, hy, hyx⟩ := hHK x.2
    have hy_eq : y = x := Subtype.ext hyx
    exact hy_eq ▸ hy
  obtain ⟨d, ι, hι, p, hp, e, ⟨φ₀⟩⟩ := @AddCommGroup.equiv_free_prod_directSum_zmod H _ hH_fg
  let F := DirectSum ι (fun i ↦ ZMod (p i ^ e i))
  obtain ⟨hNeZero⟩ : Nonempty (∀ i : ι, NeZero (p i ^ e i)) :=
    ⟨fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩⟩
  obtain ⟨hFintype⟩ : Nonempty (Fintype F) :=
    ⟨Fintype.ofEquiv (∀ i : ι, ZMod (p i ^ e i)) DFinsupp.equivFunOnFintype.symm⟩
  let φ₁ : (Fin d →₀ ℤ) ≃+ (Fin d → ℤ) :=
    { Finsupp.equivFunOnFinite with
      map_add' := fun _ _ ↦ rfl }
  let φ : H ≃+ (Fin d → ℤ) × F := φ₀.trans (φ₁.prodCongr (AddEquiv.refl F))
  let B' : Finset ((Fin d → ℤ) × F) := B_H.map φ.toEquiv.toEmbedding
  let m : ℕ := B'.sup fun b ↦ Finset.univ.sup fun i : Fin d ↦ (b.1 i).natAbs
  -- Since ((n + 2m) / n)^d = (1 + 2m / n)^d → 1 < 1 + ε as n → ∞, pick large n ≥ 1.
  have htend : Tendsto (fun n : ℕ ↦ (1 + (2 * (m : ℝ)) / ((n : ℝ) + 1)) ^ d) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (2 * (m : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds (x := 2 * (m : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    simpa using h1.pow d
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))).exists
  let n : ℕ := N + 1
  have hn_pos : 0 < n := Nat.succ_pos N
  have hn_bound : (1 + (2 * (m : ℝ)) / (n : ℝ)) ^ d < 1 + ε := by
    simpa [n] using hN
  let Y' := boxTile d F n
  have hY'_tile := isTileWith_boxTile d F hn_pos
  have hBY'_sub : B' + Y' ⊆
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(m : ℤ)) ((n : ℤ) + (m : ℤ))) ×ˢ
        Finset.univ := by
    intro x hx
    obtain ⟨b, hb, y, hy, rfl⟩ := Finset.mem_add.mp hx
    simp only [Y', boxTile, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Ico,
      Finset.mem_univ, and_true] at hy ⊢
    intro i
    have hbi : (b.1 i).natAbs ≤ m :=
      le_trans (Finset.le_sup (f := fun j : Fin d ↦ (b.1 j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun b' : (Fin d → ℤ) × F ↦
          Finset.univ.sup fun j : Fin d ↦ (b'.1 j).natAbs) hb)
    have hbi_abs : |b.1 i| ≤ (m : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hbi
    have hbi_bounds := abs_le.mp hbi_abs
    have hyi := hy i
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  have hBY'_card : (B' + Y').card ≤ (n + 2 * m) ^ d * Fintype.card F := by
    refine (Finset.card_le_card hBY'_sub).trans ?_
    simp only [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Int.card_Ico,
      Finset.prod_const, Fintype.card_fin]
    have hsub : (n : ℤ) + (m : ℤ) - -(m : ℤ) = ((n + 2 * m : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub, Int.toNat_natCast]
  let Y_H : Finset H := Y'.map φ.symm.toEquiv.toEmbedding
  have hYH_tile : IsTileWith Y_H (φ.symm '' _) := hY'_tile.comap_addEquiv φ
  obtain ⟨Z_G, hYG_tile⟩ := hYH_tile.lift_subgroup
  let Y : Finset G := Y_H.map (Function.Embedding.subtype (· ∈ H))
  refine ⟨Y, ⟨Z_G, hYG_tile⟩, ?_⟩
  have hY_card : Y.card = n ^ d * Fintype.card F := by
    simp [Y, Y_H, Y', card_boxTile]
  have hBY_card : (B + Y).card = (B' + Y').card := by
    have h1 : B + Y = (B_H + Y_H).map (Function.Embedding.subtype (· ∈ H)) := by
      rw [← hB_map]
      ext x
      simp only [Y, Finset.mem_add, Finset.mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨b + y, ⟨b, hb, y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨b, hb, y, hy, rfl⟩, rfl⟩
        exact ⟨b, ⟨b, hb, rfl⟩, y, ⟨y, hy, rfl⟩, rfl⟩
    have h2 : B_H + Y_H = (B' + Y').map φ.symm.toEquiv.toEmbedding := by
      ext x
      simp only [B', Y_H, Finset.mem_add, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨b, hb, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨φ b + y, ⟨φ b, ⟨b, hb, rfl⟩, y, hy, rfl⟩, by simp [map_add]⟩
      · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, y, hy, rfl⟩, rfl⟩
        exact ⟨b, hb, φ.symm y, ⟨y, hy, rfl⟩, by simp [map_add]⟩
    rw [h1, h2, Finset.card_map, Finset.card_map]
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by
    exact_mod_cast hYG_tile.nonempty.card_pos
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  calc
    ((B + Y).card : ℝ) / (Y.card : ℝ)
        = ((B' + Y').card : ℝ) / ((n ^ d * Fintype.card F : ℕ) : ℝ) := by
      rw [hBY_card, hY_card]
    _ ≤ (((n + 2 * m) ^ d * Fintype.card F : ℕ) : ℝ) / ((n ^ d * Fintype.card F : ℕ) : ℝ) := by
      gcongr
    _ = (((n : ℝ) + 2 * (m : ℝ)) / (n : ℝ)) ^ d := by
      push_cast
      rw [mul_div_mul_right _ _ (ne_of_gt hF_pos), ← div_pow]
    _ = (1 + (2 * (m : ℝ)) / (n : ℝ)) ^ d := by
      congr 1
      rw [add_div, div_self (ne_of_gt hn_real_pos)]
    _ < 1 + ε := hn_bound

/-- **Lemma 4.4** (`\label{aligno}`, `banach-ruzsa-v4.tex` lines 445–447):
For every finite `B ⊆ G` and `ε > 0`, there is a finite nonempty `C ⊆ G` such that
`|B + C| / |C| < 1 + ε`. -/
theorem exists_finset_card_add_div_lt [DecidableEq G] (B : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset G, C.Nonempty ∧ ((B + C).card : ℝ) / (C.card : ℝ) < 1 + ε := by
  obtain ⟨Y, hY, hlt⟩ := exists_tile_card_add_div_lt B hε
  exact ⟨Y, hY.nonempty, hlt⟩

/-- **Lemma 9.9** (`banach-ruzsa-v4.tex` lines 1008–1010):
In an infinite commutative group `G`, there are arbitrarily large finite tiles. -/
theorem exists_tile_card_gt [Infinite G] (N : ℕ) :
    ∃ Y : Finset G, IsTile Y ∧ N < Y.card := by
  classical
  obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq G (2 * (N + 1))
  obtain ⟨Y, hY, hlt⟩ := exists_tile_card_add_div_lt B zero_lt_one
  refine ⟨Y, hY, ?_⟩
  obtain ⟨y₀, hy₀⟩ := hY.nonempty
  have hB_le : B.card ≤ (B + Y).card := by
    have hsub : B.image (· + y₀) ⊆ B + Y := fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.add_mem_add hb hy₀
    rw [← Finset.card_image_of_injective B (add_left_injective y₀)]
    exact Finset.card_le_card hsub
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  rw [div_lt_iff₀ hY_pos] at hlt
  have h1 : 2 * ((N : ℝ) + 1) ≤ ((B + Y).card : ℝ) := by
    have hB_le' : 2 * (N + 1) ≤ (B + Y).card := hB ▸ hB_le
    exact_mod_cast hB_le'
  have h2 : ((N + 1 : ℕ) : ℝ) < (Y.card : ℝ) := by
    push_cast
    linarith
  have h3 : N + 1 < Y.card := by exact_mod_cast h2
  omega

/-! ### Transfinite disjoint translates of a family of finite sets -/

/-- Transfinite construction of disjoint translates (`banach-ruzsa-v4.tex` lines 688–691 and
1148–1151):
In an infinite commutative group `G`, for any family `ℬ : Set (Finset G)` of finite subsets of `G`
and any finite subset `K : Finset G`, there exists a map `t : ℬ → G` such that the shifted sets
`((B : Set G) + (K : Set G)) + {t B}` are pairwise disjoint for distinct `B ∈ ℬ`. -/
theorem exists_disjoint_translates_of_finset_family [Infinite G] [DecidableEq G]
    (ℬ : Set (Finset G)) (K : Finset G) :
    ∃ t : ℬ → G, Pairwise fun B₁ B₂ : ℬ ↦
      Disjoint (((B₁.1 + K : Finset G) : Set G).image (· + t B₁))
        (((B₂.1 + K : Finset G) : Set G).image (· + t B₂)) := by
  classical
  have hcard : #ℬ ≤ #G := by
    calc
      #ℬ ≤ #(Finset G) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = #G := Cardinal.mk_finset_of_infinite G
  obtain ⟨r, hr_wo, hr_card⟩ :
      ∃ r : ℬ → ℬ → Prop, IsWellOrder ℬ r ∧ ∀ b : ℬ, #{a : ℬ // r a b} < #G := by
    obtain ⟨r0, hr0_wo, hr0_type⟩ := Cardinal.exists_ord_eq ℬ
    have htype : Ordinal.type r0 ≤ (#G).ord :=
      hr0_type.symm.le.trans (Cardinal.ord_le_ord.mpr hcard)
    refine ⟨r0, hr0_wo, fun b ↦ ?_⟩
    have hlt : Ordinal.typein r0 b < (#G).ord :=
      (Ordinal.typein_lt_type r0 b).trans_le htype
    have hcard_lt : (Ordinal.typein r0 b).card < #G :=
      Cardinal.lt_ord.mp hlt
    simpa [Ordinal.card_typein] using hcard_lt
  have hwf : WellFounded r := hr_wo.wf
  -- Helper proving that the union of finitely-many translates over {a // r a b} has card < #G.
  have hbad_card_lt : ∀ (b : ℬ) (f : ∀ a : ℬ, r a b → G),
      #(⋃ a : {a : ℬ // r a b},
        ((((a.1.1 + K) - (b.1 + K) : Finset G) : Set G).image (· + f a.1 a.2))) < #G := by
    intro b f
    let S : {a : ℬ // r a b} → Set G := fun a ↦
      ((((a.1.1 + K) - (b.1 + K) : Finset G) : Set G).image (· + f a.1 a.2))
    have hS_fin : ∀ a, (S a).Finite := fun a ↦
      ((a.1.1 + K - (b.1 + K)).finite_toSet.image _)
    rcases lt_or_eq_of_le (Cardinal.aleph0_le_mk G) with hG_unc | hG_cnt
    · have h1 : #(⋃ a, S a) ≤ #{a : ℬ // r a b} * ⨆ a, #(S a) :=
        Cardinal.mk_iUnion_le S
      have h2 : (⨆ a, #(S a)) ≤ ℵ₀ :=
        ciSup_le' fun a ↦ (hS_fin a).lt_aleph0.le
      calc
        #(⋃ a, S a) ≤ #{a : ℬ // r a b} * ⨆ a, #(S a) := h1
        _ ≤ #{a : ℬ // r a b} * ℵ₀ := mul_le_mul_of_nonneg_left h2 zero_le
        _ ≤ max (#{a : ℬ // r a b}) ℵ₀ := Cardinal.mul_le_max_of_aleph0_le_right le_rfl
        _ < #G := max_lt (hr_card b) hG_unc
    · have hFin : Finite {a : ℬ // r a b} := by
        rw [← Cardinal.lt_aleph0_iff_finite, hG_cnt]
        exact hr_card b
      have hbad_fin : (⋃ a, S a).Finite := @Set.finite_iUnion _ _ hFin S hS_fin
      rw [← hG_cnt]
      exact hbad_fin.lt_aleph0
  let step : ∀ b : ℬ, (∀ a : ℬ, r a b → G) → G := fun b ih ↦
    let bad : Set G :=
      ⋃ a : {a : ℬ // r a b},
        ((((a.1.1 + K) - (b.1 + K) : Finset G) : Set G).image (· + ih a.1 a.2))
    have hcompl_ne : (badᶜ : Set G).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
      have hlt := hbad_card_lt b ih
      change #bad < #G at hlt
      rw [hempty, Cardinal.mk_univ] at hlt
      exact lt_irrefl _ hlt
    Classical.choose hcompl_ne
  let t : ℬ → G := hwf.fix step
  refine ⟨t, fun b₁ b₂ hne ↦ ?_⟩
  have havoid : ∀ a b : ℬ, r a b →
      Disjoint (((a.1 + K : Finset G) : Set G).image (· + t a))
        (((b.1 + K : Finset G) : Set G).image (· + t b)) := by
    intro a b hrab
    have ht : t b = step b (fun a' _ ↦ t a') := hwf.fix_eq step b
    let bad : Set G :=
      ⋃ a' : {a' : ℬ // r a' b},
        ((((a'.1.1 + K) - (b.1 + K) : Finset G) : Set G).image (· + t a'.1))
    have htb_not_mem : t b ∉ bad := by
      have hcompl_ne : (badᶜ : Set G).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
        have hlt := hbad_card_lt b (fun a' _ ↦ t a')
        change #bad < #G at hlt
        rw [hempty, Cardinal.mk_univ] at hlt
        exact lt_irrefl _ hlt
      have hspec : step b (fun a' _ ↦ t a') ∈ badᶜ := Classical.choose_spec hcompl_ne
      rwa [← ht] at hspec
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    apply htb_not_mem
    refine Set.mem_iUnion.mpr ⟨⟨a, hrab⟩, ?_⟩
    refine ⟨x - y, Finset.sub_mem_sub hx hy, ?_⟩
    change y + t b = x + t a at hyx
    change (x - y) + t a = t b
    calc
      (x - y) + t a = (x + t a) - y := by abel
      _ = (y + t b) - y := by rw [← hyx]
      _ = t b := add_sub_cancel_left y (t b)
  rcases trichotomous_of r b₁ b₂ with hr12 | rfl | hr21
  · exact havoid b₁ b₂ hr12
  · exact (hne rfl).elim
  · exact (havoid b₂ b₁ hr21).symm

end Papers.arxiv_2511_18064
