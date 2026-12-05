module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CoordCompression
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Papers.arxiv_2512_14403.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
# Linear/Freiman Reduction and Coordinate Compression

This module formalizes Section 2 (*Compressions and Brunn--Minkowski*, coordinate compression and
linear/Freiman reductions) of *On exponential Freiman dimension* (`arXiv:2512.14403`), recalling
the Section 2 coordinate-compression definitions and `Fact`s from
`PaperLib.Combinatorics.Additive.CoordCompression` and reducing a finite subset $A$ of a real
vector space $E$ containing a non-degenerate $d$-parallelepiped ($d \ge 1$) to a downward-closed
subset $A' \subseteq \mathbb{N}^d$ containing $\{0, 1\}^d$ with $|A'| = |A|$ and
$|A' + A'| \le |A + A|$.

## Main declarations

* `Papers.arxiv_2512_14403.IsCoordDownSet`, `Papers.arxiv_2512_14403.IsDownSet`,
  `Papers.arxiv_2512_14403.isDownSet_add`,
  `Papers.arxiv_2512_14403.coordCompress`, `Papers.arxiv_2512_14403.fullCoordCompress`:
  transparent 1-to-1 recalls of coordinatewise/full downward-closedness, Minkowski sum of
  down-sets, and coordinate compressions from `PaperLib.Combinatorics.Additive.CoordCompression`.
* `Papers.arxiv_2512_14403.isDownSet_fullCoordCompress`,
  `Papers.arxiv_2512_14403.card_fullCoordCompress`,
  `Papers.arxiv_2512_14403.card_add_self_coordCompress_le`,
  `Papers.arxiv_2512_14403.card_add_self_fullCoordCompress_le`: 1-to-1 recalls of Section 2
  `Fact` 1 (`facttt`, down-set and cardinality preservation) and `Fact` 2 (sumset non-expansion).
* `Papers.arxiv_2512_14403.parallelepiped_freimanIso_real`: affine/linear 2-Freiman isomorphism
  from `ContainsParallelepiped A d` in a real vector space $E$ ($d \ge 1$) to a subset
  $A_0 \subseteq \mathbb{R}^d$ containing $\{0, 1\}^d$ with $|A_0| = |A|$ and
  $|A_0 + A_0| = |A + A|$.
* `Papers.arxiv_2512_14403.parallelepiped_reduction_real`: existential projection of
  `parallelepiped_freimanIso_real` onto $A_0 \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2512_14403.iteratedCompression_facts`: bundled summary of the two
  iterated-compression `Fact`s.
* `Papers.arxiv_2512_14403.natDownSet_of_real`: extraction of a downward-closed subset
  $A' \subseteq \mathbb{N}^d$ containing $\{0, 1\}^d$ from $A_0 \subseteq \mathbb{R}^d$ with
  $|A'| = |A_0|$ and $|A' + A'| \le |A_0 + A_0|$.
* `Papers.arxiv_2512_14403.downSet_reduction_nat`: full reduction from
  `ContainsParallelepiped A d` in $E$ ($d \ge 1$) to a downward-closed subset
  $A' \subseteq \mathbb{N}^d$ containing $\{0, 1\}^d$ with $|A'| = |A|$ and
  $|A' + A'| \le |A + A|$.

## Source correspondence

From `A+A_cubes_arxiv.tex` (Section 2, lines 356--428):
* Lines 358--360: `parallelepiped_freimanIso_real`, `parallelepiped_reduction_real`.
* Line 380: `isDownSet_add`.
* Lines 398--428 (`facttt` 1 & 2): `IsCoordDownSet`, `IsDownSet`, `coordCompress`,
  `fullCoordCompress`, `isDownSet_fullCoordCompress`, `card_fullCoordCompress`,
  `card_add_self_coordCompress_le`, `card_add_self_fullCoordCompress_le`,
  `iteratedCompression_facts`, `natDownSet_of_real`, `downSet_reduction_nat`.

## Source notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2512_14403

/-! ### Section 2 Definitions and Compression `Fact`s -/

section CoordCompressionRecall

/-- Coordinatewise downward-closedness in coordinate `i`, recalling `Finset.IsCoordDownSet`. -/
abbrev IsCoordDownSet {ι R : Type*} [DecidableEq ι] [NatCast R]
    (i : ι) (A : Finset (ι → R)) : Prop :=
  Finset.IsCoordDownSet i A

/-- Downward-closedness in all coordinates, recalling `Finset.IsDownSet`. -/
abbrev IsDownSet {ι R : Type*} [DecidableEq ι] [NatCast R]
    (A : Finset (ι → R)) : Prop :=
  Finset.IsDownSet A

/-- Minkowski sum of two down-sets is a down-set (Section 2, line 380). -/
theorem isDownSet_add {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddMonoidWithOne R] [DecidableEq R] {A B : Finset (ι → R)}
    (hA : IsDownSet A) (hB : IsDownSet B) :
    IsDownSet (A + B) :=
  Finset.IsDownSet.add hA hB

/-- Single-coordinate compression along coordinate `i`, recalling `Finset.coordCompress`. -/
abbrev coordCompress {ι R : Type*} [Fintype ι] [DecidableEq ι] [NatCast R] [DecidableEq R]
    (i : ι) (A : Finset (ι → R)) : Finset (ι → R) :=
  Finset.coordCompress i A

/-- Iterated coordinate compression across all $d$ coordinates, recalling
`Finset.fullCoordCompress`. -/
abbrev fullCoordCompress {R : Type*} [NatCast R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) : Finset (Fin d → R) :=
  Finset.fullCoordCompress d A

/-- Full coordinate compression produces a down-set (Section 2, `Fact` 1). -/
theorem isDownSet_fullCoordCompress {R : Type*} [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    IsDownSet (fullCoordCompress d A) :=
  Finset.isDownSet_fullCoordCompress d A

/-- Full coordinate compression preserves cardinality (Section 2, `Fact` 1). -/
theorem card_fullCoordCompress {R : Type*} [AddMonoidWithOne R] [CharZero R] [DecidableEq R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    (fullCoordCompress d A).card = A.card :=
  Finset.card_fullCoordCompress d A

/-- Single-coordinate compression does not increase $|A + A|$ (Section 2, `Fact` 2). -/
theorem card_add_self_coordCompress_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ι) (A : Finset (ι → R)) :
    (coordCompress i A + coordCompress i A).card ≤ (A + A).card :=
  Finset.card_add_self_coordCompress_le i A

/-- Full coordinate compression does not increase $|A + A|$ (Section 2, `Fact` 2). -/
theorem card_add_self_fullCoordCompress_le {R : Type*}
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : ℕ) (A : Finset (Fin d → R)) :
    (fullCoordCompress d A + fullCoordCompress d A).card ≤ (A + A).card :=
  Finset.card_add_self_fullCoordCompress_le d A

end CoordCompressionRecall

/-! ### Linear and 2-Freiman Reduction to `Fin d → ℝ` -/

section LinearReduction

private lemma exists_notMem_finset_real (S : Finset ℝ) : ∃ r : ℝ, r ∉ S :=
  @Infinite.exists_notMem_finset ℝ
    (Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective) S

private lemma exists_linear_vanish_on_and_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (S : Finset E) (hS : ∀ z ∈ S, z ∉ W) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, W ≤ LinearMap.ker ℓ ∧ ∀ z ∈ S, ℓ z ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine ⟨0, ?_, fun _ hz ↦ (Finset.notMem_empty _ hz).elim⟩
    intro x _
    simp
  | insert z S hzS ih =>
    have hS' : ∀ s ∈ S, s ∉ W := fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
    obtain ⟨ℓ₀, hW₀, hne₀⟩ := ih hS'
    by_cases hℓz : ℓ₀ z ≠ 0
    · refine ⟨ℓ₀, hW₀, fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact hℓz
      · exact hne₀ s hs'
    · push Not at hℓz
      have hzW : z ∉ W := hS z (Finset.mem_insert_self z S)
      obtain ⟨ℓ₁, hℓ₁z, hW₁⟩ := Submodule.exists_le_ker_of_notMem hzW
      let bad : Finset ℝ :=
        insert 0 ((S.filter fun s ↦ ℓ₁ s ≠ 0).image fun s ↦ -(ℓ₀ s) / ℓ₁ s)
      obtain ⟨c, hc⟩ := exists_notMem_finset_real bad
      have hc0 : c ≠ 0 := fun h ↦ hc (by simp [bad, h])
      refine ⟨ℓ₀ + c • ℓ₁, ?_, fun s hs ↦ ?_⟩
      · intro w hw
        have hw₀ : ℓ₀ w = 0 := hW₀ hw
        have hw₁ : ℓ₁ w = 0 := hW₁ hw
        simp [LinearMap.mem_ker, hw₀, hw₁]
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp [hℓz, hc0, hℓ₁z]
        · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          by_cases hs1 : ℓ₁ s = 0
          · simp [hs1, hne₀ s hs']
          · intro hzero
            apply hc
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, ?_, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hs', hs1⟩
            · exact (div_eq_iff hs1).mpr (by linarith)

private lemma exists_linearMap_injOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} (hd : 1 ≤ d) {v : Fin d → E} (hli : LinearIndependent ℝ v) (B : Finset E) :
    ∃ L : E →ₗ[ℝ] (Fin d → ℝ), (∀ i : Fin d, L (v i) = Pi.single i 1) ∧ Set.InjOn L B := by
  classical
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  let b : Module.Basis (Fin d) ℝ W := Module.Basis.span hli
  obtain ⟨f₀, hf₀⟩ := LinearMap.exists_extend (b.equivFun : W →ₗ[ℝ] (Fin d → ℝ))
  have hf₀_apply : ∀ w : W, f₀ (w : E) = b.equivFun w := fun w ↦
    DFunLike.congr_fun hf₀ w
  have hf₀_v : ∀ i : Fin d, f₀ (v i) = Pi.single i 1 := by
    intro i
    have hiW : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    rw [hf₀_apply ⟨v i, hiW⟩]
    have hbi : (⟨v i, hiW⟩ : W) = b i := (Module.Basis.span_apply hli i).symm
    rw [hbi]
    ext j
    rw [Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  let D : Finset E := (B.product B).image (fun p ↦ p.1 - p.2)
  let S₀ : Finset E := D.filter (· ∉ W)
  have hS₀ : ∀ z ∈ S₀, z ∉ W := fun z hz ↦ (Finset.mem_filter.mp hz).2
  obtain ⟨ℓ, hWℓ, hℓ_ne⟩ := exists_linear_vanish_on_and_ne_zero W S₀ hS₀
  let i₀ : Fin d := ⟨0, hd⟩
  let bad : Finset ℝ := S₀.image fun z ↦ -(f₀ z i₀) / ℓ z
  obtain ⟨t, ht⟩ := exists_notMem_finset_real bad
  let L : E →ₗ[ℝ] (Fin d → ℝ) :=
    f₀ + (LinearMap.toSpanSingleton ℝ (Fin d → ℝ) (Pi.single i₀ (1 : ℝ))).comp (t • ℓ)
  refine ⟨L, fun i ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have hiW : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
    have hℓv : ℓ (v i) = 0 := hWℓ hiW
    simp [L, hf₀_v i, hℓv]
  · by_contra hne
    have hz_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hzD : x - y ∈ D :=
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    have hLz : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    by_cases hzW : x - y ∈ W
    · have hℓz : ℓ (x - y) = 0 := hWℓ hzW
      have hf₀z : f₀ (x - y) = 0 := by simpa [L, hℓz] using hLz
      have hbw : b.equivFun ⟨x - y, hzW⟩ = 0 := by
        rw [← hf₀_apply ⟨x - y, hzW⟩]
        exact hf₀z
      have hw0 : (⟨x - y, hzW⟩ : W) = 0 := b.equivFun.injective (by simpa using hbw)
      exact hz_ne (congr_arg Subtype.val hw0)
    · have hzS₀ : x - y ∈ S₀ := Finset.mem_filter.mpr ⟨hzD, hzW⟩
      have hℓz : ℓ (x - y) ≠ 0 := hℓ_ne (x - y) hzS₀
      have hcoord : (L (x - y)) i₀ = 0 := congr_fun hLz i₀
      have hcalc : f₀ (x - y) i₀ + t * ℓ (x - y) = 0 := by
        simpa [L, Pi.single_apply] using hcoord
      apply ht
      refine Finset.mem_image.mpr ⟨x - y, hzS₀, ?_⟩
      exact (div_eq_iff hℓz).mpr (by linarith)

/-- Given a finite set $A \subset E$ in a real vector space containing a non-degenerate
$d$-dimensional parallelepiped ($d \ge 1$), there exist a map $\varphi : E \to \mathbb{R}^d$ and a
finite set $A_0 \subset \mathbb{R}^d$ such that $\varphi$ is an additive $2$-Freiman isomorphism
from $A$ onto $A_0$, $|A_0| = |A|$, $|A_0 + A_0| = |A + A|$, and $\{0, 1\}^d \subseteq A_0$. -/
theorem parallelepiped_freimanIso_real
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) (hP : ContainsParallelepiped A d) :
    ∃ (φ : E → Fin d → ℝ) (A₀ : Finset (Fin d → ℝ)),
      IsAddFreimanIso 2 (A : Set E) (A₀ : Set (Fin d → ℝ)) φ ∧
      A₀.card = A.card ∧
      (A₀ + A₀).card = (A + A).card ∧
      ∀ u : Fin d → Fin 2, (fun i ↦ ((u i).val : ℝ)) ∈ A₀ := by
  classical
  obtain ⟨v₀, v, hli, hmem⟩ := (containsParallelepiped_def A d).mp hP
  let A₁ : Finset E := A.image fun x ↦ x - v₀
  have hsub_inj : Function.Injective (fun x : E ↦ x - v₀) := fun x y h ↦ sub_left_inj.mp h
  have hA₁_card : A₁.card = A.card := Finset.card_image_of_injective A hsub_inj
  have hA₁_add_eq : A₁ + A₁ = (A + A).image fun x ↦ x - (v₀ + v₀) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, A₁]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a - v₀, ⟨a, ha, rfl⟩, b - v₀, ⟨b, hb, rfl⟩, by abel⟩
  have hsub2_inj : Function.Injective (fun x : E ↦ x - (v₀ + v₀)) :=
    fun x y h ↦ sub_left_inj.mp h
  have hA₁_add_card : (A₁ + A₁).card = (A + A).card := by
    rw [hA₁_add_eq, Finset.card_image_of_injective _ hsub2_inj]
  have hA₁_cube : ∀ u : Fin d → Fin 2, (∑ i, ((u i).val : ℝ) • v i) ∈ A₁ := by
    intro u
    refine Finset.mem_image.mpr ⟨v₀ + ∑ i, ((u i).val : ℝ) • v i, ?_, by abel⟩
    simpa using hmem u
  have hzeroA₁ : (0 : E) ∈ A₁ := by simpa using hA₁_cube 0
  let B₁ : Finset E := A₁ + A₁
  obtain ⟨L, hL_v, hL_injB₁⟩ := exists_linearMap_injOn hd hli B₁
  have hA₁_sub_B₁ : A₁ ⊆ B₁ := by
    intro a ha
    have hmem0 : a + 0 ∈ A₁ + A₁ := Finset.add_mem_add ha hzeroA₁
    simpa [B₁] using hmem0
  have hL_injA₁ : Set.InjOn L A₁ := hL_injB₁.mono (Finset.coe_subset.mpr hA₁_sub_B₁)
  let φ : E → Fin d → ℝ := fun x ↦ L (x - v₀)
  let A₀ : Finset (Fin d → ℝ) := A.image φ
  have hA₀_eq : A₀ = A₁.image L := by
    ext y
    simp only [Finset.mem_image, A₀, A₁, φ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - v₀, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hφ_injA : Set.InjOn φ A := by
    intro a ha b hb hab
    have ha₁ : a - v₀ ∈ A₁ := Finset.mem_image_of_mem _ ha
    have hb₁ : b - v₀ ∈ A₁ := Finset.mem_image_of_mem _ hb
    exact sub_left_inj.mp (hL_injA₁ ha₁ hb₁ hab)
  refine ⟨φ, A₀, ?_, ?_, ?_, ?_⟩
  · refine isAddFreimanIso_two.mpr ⟨?_, ?_⟩
    · rw [Finset.coe_image]
      exact hφ_injA.bijOn_image
    · intro a ha b hb c hc e he
      have ha₁ : a - v₀ ∈ A₁ := Finset.mem_image_of_mem _ ha
      have hb₁ : b - v₀ ∈ A₁ := Finset.mem_image_of_mem _ hb
      have hc₁ : c - v₀ ∈ A₁ := Finset.mem_image_of_mem _ hc
      have he₁ : e - v₀ ∈ A₁ := Finset.mem_image_of_mem _ he
      have hab₁ : (a - v₀) + (b - v₀) ∈ B₁ := Finset.add_mem_add ha₁ hb₁
      have hce₁ : (c - v₀) + (e - v₀) ∈ B₁ := Finset.add_mem_add hc₁ he₁
      have hsub_iff : (a - v₀) + (b - v₀) = (c - v₀) + (e - v₀) ↔ a + b = c + e := by
        have h1 : (a - v₀) + (b - v₀) = (a + b) - (v₀ + v₀) := by abel
        have h2 : (c - v₀) + (e - v₀) = (c + e) - (v₀ + v₀) := by abel
        rw [h1, h2, sub_left_inj]
      calc
        φ a + φ b = φ c + φ e
          ↔ L (a - v₀) + L (b - v₀) = L (c - v₀) + L (e - v₀) := Iff.rfl
        _ ↔ L ((a - v₀) + (b - v₀)) = L ((c - v₀) + (e - v₀)) := by
          rw [map_add, map_add]
        _ ↔ (a - v₀) + (b - v₀) = (c - v₀) + (e - v₀) :=
          hL_injB₁.eq_iff hab₁ hce₁
        _ ↔ a + b = c + e := hsub_iff
  · rw [hA₀_eq, Finset.card_image_of_injOn hL_injA₁, hA₁_card]
  · have himg_add : A₀ + A₀ = B₁.image L := by
      rw [hA₀_eq]
      ext z
      simp only [Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, Finset.add_mem_add ha hb, map_add L a b⟩
      · rintro ⟨_, hmem_ab, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmem_ab
        exact ⟨L a, ⟨a, ha, rfl⟩, L b, ⟨b, hb, rfl⟩, (map_add L a b).symm⟩
    rw [himg_add, Finset.card_image_of_injOn hL_injB₁, hA₁_add_card]
  · intro u
    rw [hA₀_eq]
    refine Finset.mem_image.mpr ⟨∑ i, ((u i).val : ℝ) • v i, hA₁_cube u, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hL_v]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]

/-- Given a finite set $A \subset E$ in a real vector space containing a non-degenerate
$d$-dimensional parallelepiped ($d \ge 1$), there exists a finite set $A_0 \subset \mathbb{R}^d$
with $|A_0| = |A|$, $|A_0 + A_0| = |A + A|$, and $\{0, 1\}^d \subseteq A_0$. -/
theorem parallelepiped_reduction_real
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) (hP : ContainsParallelepiped A d) :
    ∃ A₀ : Finset (Fin d → ℝ),
      A₀.card = A.card ∧
      (A₀ + A₀).card = (A + A).card ∧
      ∀ u : Fin d → Fin 2, (fun i ↦ ((u i).val : ℝ)) ∈ A₀ := by
  obtain ⟨_, A₀, _, hcard, hadd, hbool⟩ := parallelepiped_freimanIso_real hd hP
  exact ⟨A₀, hcard, hadd, hbool⟩

end LinearReduction

/-! ### Coordinate Compression to a `ℕ`-Down-Set -/

section CompressionReduction

/-- Coordinate-compression properties: iterated compression `Finset.fullCoordCompress d A`
produces a down-set of the same cardinality as `A`, single-coordinate compressions do not increase
`|(· + ·)|`, and iterated compression does not increase `|(· + ·)|`. -/
theorem iteratedCompression_facts (d : ℕ) (A : Finset (Fin d → ℝ)) :
    Finset.IsDownSet (Finset.fullCoordCompress d A) ∧
    (Finset.fullCoordCompress d A).card = A.card ∧
    (∀ i : Fin d,
      (Finset.coordCompress i A + Finset.coordCompress i A).card ≤ (A + A).card) ∧
    (Finset.fullCoordCompress d A + Finset.fullCoordCompress d A).card ≤ (A + A).card :=
  ⟨Finset.isDownSet_fullCoordCompress d A,
   Finset.card_fullCoordCompress d A,
   fun i ↦ Finset.card_add_self_coordCompress_le i A,
   Finset.card_add_self_fullCoordCompress_le d A⟩

/-- Given a finite subset $A_0 \subset \mathbb{R}^d$ containing $\{0, 1\}^d$, coordinate
compression produces a downward-closed subset $A' \subseteq \mathbb{N}^d$ containing $\{0, 1\}^d$
with $|A'| = |A_0|$ and $|A' + A'| \le |A_0 + A_0|$. -/
theorem natDownSet_of_real {d : ℕ} {A₀ : Finset (Fin d → ℝ)}
    (hbool : ∀ u : Fin d → Fin 2, (fun i ↦ ((u i).val : ℝ)) ∈ A₀) :
    ∃ A' : Finset (Fin d → ℕ),
      A'.card = A₀.card ∧
      (A' + A').card ≤ (A₀ + A₀).card ∧
      (∀ u ∈ A', ∀ v : Fin d → ℕ, v ≤ u → v ∈ A') ∧
      (∀ u : Fin d → Fin 2, (fun i ↦ (u i).val) ∈ A') := by
  classical
  let C : Finset (Fin d → ℝ) := Finset.fullCoordCompress d A₀
  have hC_down : Finset.IsDownSet C := Finset.isDownSet_fullCoordCompress d A₀
  have hC_card : C.card = A₀.card := Finset.card_fullCoordCompress d A₀
  have hC_add : (C + C).card ≤ (A₀ + A₀).card :=
    Finset.card_add_self_fullCoordCompress_le d A₀
  have hA₀_bool : ∀ x : Fin d → ℝ, (∀ k, x k = 0 ∨ x k = 1) → x ∈ A₀ := by
    intro x hx
    let u : Fin d → Fin 2 := fun k ↦ if x k = 0 then 0 else 1
    have hxu : x = fun k ↦ ((u k).val : ℝ) := by
      ext k
      rcases hx k with hk | hk <;> simp [u, hk]
    rw [hxu]
    exact hbool u
  have hC_bool : ∀ x : Fin d → ℝ, (∀ k, x k = 0 ∨ x k = 1) → x ∈ C :=
    Finset.subset_fullCoordCompress_of_boolCube d hA₀_bool
  obtain ⟨A', hA'_img, hA'_card, hA'_add, hA'_down⟩ :=
    Finset.exists_natFinset_of_isDownSet hC_down
  refine ⟨A', hA'_card.trans hC_card, hA'_add.symm ▸ hC_add, hA'_down, ?_⟩
  intro u
  have hmemC : (fun i ↦ ((u i).val : ℝ)) ∈ C := hC_bool _ fun k ↦ by
    have hlt := (u k).2
    have h01 : (u k).val = 0 ∨ (u k).val = 1 := by omega
    rcases h01 with hk | hk <;> simp [hk]
  rw [hA'_img] at hmemC
  obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hmemC
  have hvu : v = fun i ↦ (u i).val := by
    ext i
    exact Nat.cast_injective (congr_fun hv_eq i)
  exact hvu ▸ hv

/-- Parallelepiped-to-down-set reduction: given a finite set $A \subset E$ containing a
non-degenerate $d$-parallelepiped ($d \ge 1$), there exists a downward-closed finite set
$A' \subseteq \mathbb{N}^d$ containing $\{0, 1\}^d$ with $|A'| = |A|$ and
$|A' + A'| \le |A + A|$. -/
theorem downSet_reduction_nat
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) (hP : ContainsParallelepiped A d) :
    ∃ A' : Finset (Fin d → ℕ),
      A'.card = A.card ∧
      (A' + A').card ≤ (A + A).card ∧
      (∀ u ∈ A', ∀ v : Fin d → ℕ, v ≤ u → v ∈ A') ∧
      (∀ u : Fin d → Fin 2, (fun i ↦ (u i).val) ∈ A') := by
  obtain ⟨A₀, hA₀_card, hA₀_add, hA₀_bool⟩ := parallelepiped_reduction_real hd hP
  obtain ⟨A', hA'_card, hA'_add, hA'_down, hA'_bool⟩ := natDownSet_of_real hA₀_bool
  exact ⟨A', hA'_card.trans hA₀_card, hA'_add.trans hA₀_add.le, hA'_down, hA'_bool⟩

end CompressionReduction

end Papers.arxiv_2512_14403
