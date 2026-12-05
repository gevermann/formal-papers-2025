module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2505_00726.Basic
public import Papers.arxiv_2505_00726.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Normalizer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Nilpotent Lie Algebras with Regular Non-Commuting Graphs

Formalization of Theorem 2.9 of `arXiv:2505.00726`, together with a self-contained proof of
Barnea--Isaacs (2003), Theorem B over an arbitrary field: any finite-dimensional nilpotent Lie
algebra in which all non-central elements have centralizers of the same dimension has nilpotency
class at most $3$.

## Main declarations

- `Papers.arxiv_2505_00726.lowerCentralSeries_three_eq_bot_of_constant_centralizer_finrank` and
  `Papers.arxiv_2505_00726.nilpotencyLength_le_three_of_constant_centralizer_finrank`:
  Barnea--Isaacs (2003), Theorem B over an arbitrary field $K$.
- `Papers.arxiv_2505_00726.lowerCentralSeries_three_eq_bot_of_isRegular_nonCommutingGraph` and
  `Papers.arxiv_2505_00726.nilpotencyLength_le_three_of_isRegular_nonCommutingGraph`:
  Theorem 2.9 (`main.tex:302-307`).
- `Papers.arxiv_2505_00726.exists_nonAbelian_nilpotent_isRegular_nonCommutingGraph`:
  joint non-vacuity witness on $\mathfrak{h}_3(\mathbb{F}_2)$.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Section 2: Theorem 2.9
  (lines 302--307), citing Barnea--Isaacs (2003), Theorem B.
-/

public section

namespace Papers.arxiv_2505_00726

section BarneaIsaacsTheoremB

private lemma jacobi_left_eq {L : Type*} [LieRing L] (a b c : L) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅a, c⁆, b⁆ + ⁅a, ⁅b, c⁆⁆ := by
  have h := lie_jacobi a b c
  have h1 : ⁅c, ⁅a, b⁆⁆ = -⁅⁅a, b⁆, c⁆ := (lie_skew c ⁅a, b⁆).symm
  have h2 : ⁅b, ⁅c, a⁆⁆ = ⁅⁅a, c⁆, b⁆ := by
    rw [← lie_skew c a, lie_neg, ← lie_skew ⁅a, c⁆ b]
  calc ⁅⁅a, b⁆, c⁆
      = ⁅⁅a, b⁆, c⁆ + (⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆) := by rw [h, add_zero]
    _ = ⁅⁅a, c⁆, b⁆ + ⁅a, ⁅b, c⁆⁆ := by rw [h1, h2]; abel

private lemma jacobi_right_eq {L : Type*} [LieRing L] (a b c : L) :
    ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ := by
  have h := jacobi_left_eq a b c
  have h1 : ⁅⁅a, c⁆, b⁆ = -⁅b, ⁅a, c⁆⁆ := (lie_skew ⁅a, c⁆ b).symm
  rw [h1] at h
  calc ⁅a, ⁅b, c⁆⁆
      = -⁅b, ⁅a, c⁆⁆ + ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅a, c⁆⁆ := by abel
    _ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ := by rw [← h]

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

private lemma mem_ucs_one_iff_mem_center (x : L) :
    x ∈ (⊥ : LieSubmodule K L L).ucs 1 ↔ x ∈ LieAlgebra.center K L := by
  rw [LieSubmodule.ucs_bot_one, ← LieAlgebra.self_module_ker_eq_center (R := K)]
  simp only [LieModule.mem_maxTrivSubmodule, LieModule.mem_ker]
  constructor
  · intro h y
    rw [← lie_skew, h y, neg_zero]
  · intro h y
    rw [← lie_skew, h y, neg_zero]

private lemma mem_ucs_two_iff (x : L) :
    x ∈ (⊥ : LieSubmodule K L L).ucs 2 ↔ ∀ y : L, ⁅y, x⁆ ∈ LieAlgebra.center K L := by
  change x ∈ ((⊥ : LieSubmodule K L L).ucs 1).normalizer ↔ _
  rw [LieSubmodule.mem_normalizer]
  simp only [mem_ucs_one_iff_mem_center]

private lemma center_le_ucs_two :
    (LieAlgebra.center K L).toSubmodule ≤ ((⊥ : LieSubmodule K L L).ucs 2).toSubmodule := by
  intro x hx
  change x ∈ (⊥ : LieSubmodule K L L).ucs 2
  rw [mem_ucs_two_iff]
  intro y
  rw [← lie_skew, (mem_center_iff K L).mp hx y, neg_zero]
  exact (LieAlgebra.center K L).zero_mem

private lemma lie_ucs_two_eq_zero_of_mem_lcs_one {u z : L}
    (hu : u ∈ LieModule.lowerCentralSeries K L L 1)
    (hz : z ∈ (⊥ : LieSubmodule K L L).ucs 2) :
    ⁅u, z⁆ = 0 := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  rw [mem_ucs_two_iff] at hz
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, -, b, -, rfl⟩ := hw
    have h1 := lie_jacobi a b z
    have hbz : ⁅b, z⁆ ∈ LieAlgebra.center K L := hz b
    have haz : ⁅z, a⁆ ∈ LieAlgebra.center K L := by
      rw [← lie_skew]
      exact (LieAlgebra.center K L).neg_mem (hz a)
    have ha0 : ⁅a, ⁅b, z⁆⁆ = 0 := by
      rw [← lie_skew, (mem_center_iff K L).mp hbz a, neg_zero]
    have hb0 : ⁅b, ⁅z, a⁆⁆ = 0 := by
      rw [← lie_skew, (mem_center_iff K L).mp haz b, neg_zero]
    rw [ha0, hb0, zero_add, zero_add] at h1
    rw [← lie_skew, h1, neg_zero]
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_lie, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [smul_lie, ihx, smul_zero]

private lemma lie_mem_lcs_add (i j : ℕ) :
    ∀ ⦃x y : L⦄, x ∈ LieModule.lowerCentralSeries K L L i →
      y ∈ LieModule.lowerCentralSeries K L L j →
      ⁅x, y⁆ ∈ LieModule.lowerCentralSeries K L L (i + j + 1) := by
  induction j generalizing i with
  | zero =>
    intro x y hx _
    have hcomm : ⁅LieModule.lowerCentralSeries K L L i, (⊤ : LieIdeal K L)⁆ =
        LieModule.lowerCentralSeries K L L (i + 0 + 1) := by
      rw [add_zero, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_comm]
    rw [← hcomm]
    exact LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top y)
  | succ j ih =>
    intro x y hx hy
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, -, b, hb, rfl⟩ := hw
      rw [jacobi_right_eq x a b]
      have hxa : ⁅x, a⁆ ∈ LieModule.lowerCentralSeries K L L (i + 1) := by
        have hcomm : ⁅LieModule.lowerCentralSeries K L L i, (⊤ : LieIdeal K L)⁆ =
            LieModule.lowerCentralSeries K L L (i + 1) := by
          rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_comm]
        rw [← hcomm]
        exact LieSubmodule.lie_mem_lie hx (LieSubmodule.mem_top a)
      have ht1 : ⁅⁅x, a⁆, b⁆ ∈ LieModule.lowerCentralSeries K L L (i + (j + 1) + 1) := by
        have hidx : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
        rw [← hidx]
        exact ih (i + 1) hxa hb
      have hxb : ⁅x, b⁆ ∈ LieModule.lowerCentralSeries K L L (i + j + 1) := ih i hx hb
      have ht2 : ⁅a, ⁅x, b⁆⁆ ∈ LieModule.lowerCentralSeries K L L (i + (j + 1) + 1) := by
        have hidx : i + (j + 1) + 1 = i + j + 1 + 1 := by omega
        rw [hidx, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hxb
      exact (LieModule.lowerCentralSeries K L L (i + (j + 1) + 1)).add_mem ht1 ht2
    | zero => rw [lie_zero]; exact (LieModule.lowerCentralSeries K L L _).zero_mem
    | add u v _ _ ihu ihv =>
      rw [lie_add]; exact (LieModule.lowerCentralSeries K L L _).add_mem ihu ihv
    | smul c u _ ihu =>
      rw [lie_smul]; exact (LieModule.lowerCentralSeries K L L _).smul_mem c ihu

private lemma finrank_range_ad_eq_of_const_centralizer [FiniteDimensional K L]
    {r : ℕ} (hr : ∀ x : L, x ∉ LieAlgebra.center K L →
      Module.finrank K (centralizerElem K L x) = r)
    {x : L} (hx : x ∉ LieAlgebra.center K L) :
    Module.finrank K (LinearMap.range (LieAlgebra.ad K L x)) = Module.finrank K L - r := by
  have hker : LinearMap.ker (LieAlgebra.ad K L x) = (centralizerElem K L x).toSubmodule := by
    ext w
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, LieSubalgebra.mem_toSubmodule, mem_centralizerElem,
      ← lie_skew, neg_eq_zero]
  have hsum := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad K L x)
  rw [hker] at hsum
  have hkr : Module.finrank K (centralizerElem K L x).toSubmodule = r := hr x hx
  omega

private lemma finrank_quot_comap_add_finrank_inf [FiniteDimensional K L]
    (f : L →ₗ[K] L) (S : Submodule K L) :
    Module.finrank K (L ⧸ S.comap f) + Module.finrank K ↥(LinearMap.range f ⊓ S) =
      Module.finrank K (LinearMap.range f) := by
  let R : Submodule K L := LinearMap.range f
  let q : L →ₗ[K] R ⧸ S.comap R.subtype :=
    (S.comap R.subtype).mkQ.comp f.rangeRestrict
  have hq_surj : Function.Surjective q :=
    (Submodule.mkQ_surjective _).comp f.surjective_rangeRestrict
  have hq_ker : LinearMap.ker q = S.comap f := by
    ext w
    simp [q, R]
  have h1 := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hq_ker] at h1
  have h2 := Submodule.finrank_quotient_add_finrank (S.comap R.subtype)
  have hmap : (S.comap R.subtype).map R.subtype = R ⊓ S := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
  have h3 := Submodule.finrank_map_subtype_eq R (S.comap R.subtype)
  rw [hmap] at h3
  have h3' : Module.finrank K ↥(R ⊓ S) = Module.finrank K ↥(LinearMap.range f ⊓ S) := rfl
  have h4 : Module.finrank K ↥R = Module.finrank K ↥(LinearMap.range f) := rfl
  have hq_top : Module.finrank K (L ⧸ S.comap f) + Module.finrank K (S.comap f) =
      Module.finrank K L :=
    Submodule.finrank_quotient_add_finrank (S.comap f)
  omega

private lemma exists_contradiction_of_lcs_three_ne_bot [FiniteDimensional K L]
    [LieRing.IsNilpotent L]
    (hconst : ∀ x y : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
      Module.finrank K (centralizerElem K L x) = Module.finrank K (centralizerElem K L y))
    (h3 : LieModule.lowerCentralSeries K L L 3 ≠ ⊥) : False := by
  have hna : ¬ IsLieAbelian L := by
    intro hab
    apply h3
    have h1 : LieModule.lowerCentralSeries K L L 1 = ⊥ :=
      (LieModule.trivial_iff_lower_central_eq_bot K L L).mp ⟨hab.trivial⟩
    exact le_bot_iff.mp ((LieModule.antitone_lowerCentralSeries K L L (by decide : 1 ≤ 3)).trans
      (le_of_eq h1))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : L, x₀ ∉ LieAlgebra.center K L := by
    by_contra h
    push Not at h
    apply hna
    rw [isLieAbelian_iff_forall_lie_eq_zero]
    intro x y
    exact (mem_center_iff K L).mp (h x) y
  set r := Module.finrank K (centralizerElem K L x₀)
  have hr : ∀ x : L, x ∉ LieAlgebra.center K L →
      Module.finrank K (centralizerElem K L x) = r :=
    fun x hx ↦ hconst x x₀ hx hx₀
  set b := Module.finrank K L - r
  have had_rank : ∀ x : L, x ∉ LieAlgebra.center K L →
      Module.finrank K (LinearMap.range (LieAlgebra.ad K L x)) = b :=
    fun x hx ↦ finrank_range_ad_eq_of_const_centralizer K L hr hx
  have hlen_gt3 : 3 < LieModule.nilpotencyLength L L := by
    by_contra hle
    push Not at hle
    let S_nil : Set ℕ := {k | LieModule.lowerCentralSeries ℤ L L k = ⊥}
    have hk_ex : S_nil.Nonempty := (LieModule.isNilpotent_iff ℤ L L).mp inferInstance
    have hmem : LieModule.lowerCentralSeries ℤ L L (LieModule.nilpotencyLength L L) = ⊥ :=
      Nat.sInf_mem hk_ex
    have hle_bot : LieModule.lowerCentralSeries ℤ L L 3 ≤ ⊥ :=
      (LieModule.antitone_lowerCentralSeries ℤ L L hle).trans (le_of_eq hmem)
    have h3z : LieModule.lowerCentralSeries ℤ L L 3 = ⊥ := le_bot_iff.mp hle_bot
    apply h3
    rw [LieSubmodule.eq_bot_iff]
    intro w hw
    have hwz : w ∈ (LieModule.lowerCentralSeries ℤ L L 3 : Set L) := by
      rw [← LieModule.coe_lowerCentralSeries_eq_int K L L 3]
      exact hw
    rw [h3z] at hwz
    simpa only [SetLike.mem_coe, LieSubmodule.mem_bot] using hwz
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, LieModule.nilpotencyLength L L = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  have hk_ge3 : 3 ≤ k := by omega
  obtain ⟨hk1, hk0⟩ := (LieModule.nilpotencyLength_eq_succ_iff (R := K) (L := L) (M := L) k).mp
    hk_eq
  set Z₁ : Submodule K L := (LieAlgebra.center K L).toSubmodule
  set Z₂ : LieSubmodule K L L := (⊥ : LieSubmodule K L L).ucs 2
  set Z₂_sub : Submodule K L := Z₂.toSubmodule
  have hLk_le_Z₁ : LieModule.lowerCentralSeries K L L k ≤ LieAlgebra.center K L := by
    intro a ha
    rw [mem_center_iff]
    intro y
    have hy : ⁅y, a⁆ ∈ LieModule.lowerCentralSeries K L L (k + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) ha
    rw [hk1, LieSubmodule.mem_bot] at hy
    rw [← lie_skew, hy, neg_zero]
  have hLk1_le_Z₂ : LieModule.lowerCentralSeries K L L (k - 1) ≤ Z₂ := by
    intro a ha
    rw [mem_ucs_two_iff]
    intro y
    apply hLk_le_Z₁
    have hsucc : k - 1 + 1 = k := by omega
    rw [← hsucc, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) ha
  have hex_u : ∃ u : L, u ∈ LieModule.lowerCentralSeries K L L (k - 2) ∧ u ∉ Z₂ := by
    by_contra h
    push Not at h
    have hle1 : LieModule.lowerCentralSeries K L L (k - 1) ≤ LieAlgebra.center K L := by
      have hsucc : k - 2 + 1 = k - 1 := by omega
      rw [← hsucc, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
      intro y _ u hu
      exact (mem_ucs_two_iff K L u).mp (h u hu) y
    apply hk0
    have hsucc : k - 1 + 1 = k := by omega
    rw [← hsucc, LieModule.lowerCentralSeries_succ, eq_bot_iff, LieSubmodule.lie_le_iff]
    intro y _ a ha
    have haZ := hle1 ha
    rw [← lie_skew, (mem_center_iff K L).mp haZ y, neg_zero]
    exact (⊥ : LieSubmodule K L L).zero_mem
  obtain ⟨u, hu_lcs, hu_notZ₂⟩ := hex_u
  have hu_lcs1 : u ∈ LieModule.lowerCentralSeries K L L 1 :=
    LieModule.antitone_lowerCentralSeries K L L (by omega : 1 ≤ k - 2) hu_lcs
  have hu_comm_Z₂ : ∀ z ∈ Z₂, ⁅u, z⁆ = 0 := fun z hz ↦
    lie_ucs_two_eq_zero_of_mem_lcs_one K L hu_lcs1 hz
  have hu_lcs1_Z₁ : ∀ a ∈ LieModule.lowerCentralSeries K L L 1, ⁅u, a⁆ ∈ LieAlgebra.center K L := by
    intro a ha
    apply hLk_le_Z₁
    have hk_eq' : k - 2 + 1 + 1 = k := by omega
    rw [← hk_eq']
    exact lie_mem_lcs_add K L (k - 2) 1 hu_lcs ha
  set ad_u : L →ₗ[K] L := LieAlgebra.ad K L u
  set C₂u : Submodule K L := Z₁.comap ad_u
  set D : Submodule K L := LinearMap.range ad_u ⊓ Z₁
  set d : ℕ := Module.finrank K D
  set m : ℕ := Module.finrank K (L ⧸ C₂u)
  have hu_notZ₁ : u ∉ LieAlgebra.center K L := by
    intro huZ
    apply hu_notZ₂
    rw [mem_ucs_two_iff]
    intro y
    rw [← lie_skew, (mem_center_iff K L).mp huZ y, neg_zero]
    exact (LieAlgebra.center K L).zero_mem
  have hmd : m + d = b := by
    have h1 := finrank_quot_comap_add_finrank_inf K L ad_u Z₁
    have hru : Module.finrank K (LinearMap.range ad_u) = b := had_rank u hu_notZ₁
    have hd_eq : Module.finrank K ↥(ad_u.range ⊓ Z₁) = d := rfl
    rw [hd_eq, hru] at h1
    exact h1
  have hex_y : ∃ y : L, y ∉ C₂u := by
    rw [mem_ucs_two_iff] at hu_notZ₂
    push Not at hu_notZ₂
    obtain ⟨y, hy⟩ := hu_notZ₂
    refine ⟨y, fun hyC ↦ hy ?_⟩
    rw [Submodule.mem_comap, LieAlgebra.ad_apply] at hyC
    rw [← lie_skew]
    exact (LieAlgebra.center K L).neg_mem hyC
  obtain ⟨y, hy_notC⟩ := hex_y
  have hy_notZ₁ : y ∉ LieAlgebra.center K L := by
    intro hyZ
    apply hy_notC
    rw [Submodule.mem_comap, LieAlgebra.ad_apply, ← lie_skew,
      (mem_center_iff K L).mp hyZ u, neg_zero]
    exact (LieAlgebra.center K L).zero_mem
  set v : L := ⁅u, y⁆
  have hv_notZ₁ : v ∉ LieAlgebra.center K L := fun hvZ ↦ hy_notC hvZ
  have hv_mem_Z₂ : v ∈ Z₂ := by
    apply hLk1_le_Z₂
    have hsucc : k - 2 + 1 = k - 1 := by omega
    rw [← hsucc]
    have hneg : ⁅y, u⁆ ∈ LieModule.lowerCentralSeries K L L (k - 2 + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hu_lcs
    change ⁅u, y⁆ ∈ LieModule.lowerCentralSeries K L L (k - 2 + 1)
    rw [← lie_skew u y]
    exact (LieModule.lowerCentralSeries K L L (k - 2 + 1)).neg_mem hneg
  set ad_v : L →ₗ[K] L := LieAlgebra.ad K L v
  have h_ad_v_Z₁ : LinearMap.range ad_v ≤ Z₁ := by
    rintro _ ⟨w, rfl⟩
    rw [LieAlgebra.ad_apply, ← lie_skew]
    exact (LieAlgebra.center K L).neg_mem ((mem_ucs_two_iff K L v).mp hv_mem_Z₂ w)
  have h_ad_v_C₂u : C₂u.map ad_v ≤ D := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, h_ad_v_Z₁ ⟨w, rfl⟩⟩
    have hw_Z₁ : ⁅u, w⁆ ∈ LieAlgebra.center K L := hw
    have hvw_eq : ad_v w = ⁅u, ⁅y, w⁆⁆ := by
      change ⁅⁅u, y⁆, w⁆ = ⁅u, ⁅y, w⁆⁆
      rw [jacobi_left_eq u y w, (mem_center_iff K L).mp hw_Z₁ y, zero_add]
    rw [hvw_eq]
    exact ⟨⁅y, w⁆, rfl⟩
  set S : Submodule K L := C₂u.map ad_v
  have hS_le_R : S ≤ LinearMap.range ad_v := by
    rintro _ ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  let R_v : Submodule K L := LinearMap.range ad_v
  let q_v : L →ₗ[K] R_v ⧸ S.comap R_v.subtype :=
    (S.comap R_v.subtype).mkQ.comp ad_v.rangeRestrict
  have hq_v_surj : Function.Surjective q_v :=
    (Submodule.mkQ_surjective _).comp ad_v.surjective_rangeRestrict
  have hC₂u_le_ker_qv : C₂u ≤ LinearMap.ker q_v := by
    intro w hw
    rw [LinearMap.mem_ker]
    change (S.comap R_v.subtype).mkQ ⟨ad_v w, ⟨w, rfl⟩⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype]
    exact Submodule.mem_map_of_mem hw
  let q_v_quot : (L ⧸ C₂u) →ₗ[K] R_v ⧸ S.comap R_v.subtype :=
    C₂u.liftQ q_v hC₂u_le_ker_qv
  have hqvq_surj : Function.Surjective q_v_quot := by
    rintro z
    obtain ⟨w, rfl⟩ := hq_v_surj z
    exact ⟨C₂u.mkQ w, rfl⟩
  have h_quot_le_m : Module.finrank K (R_v ⧸ S.comap R_v.subtype) ≤ m :=
    LinearMap.finrank_le_finrank_of_surjective hqvq_surj
  have hS_le_d : Module.finrank K S ≤ d := Submodule.finrank_mono h_ad_v_C₂u
  have h_sum_v : Module.finrank K (R_v ⧸ S.comap R_v.subtype) + Module.finrank K S = b := by
    have h1 := Submodule.finrank_quotient_add_finrank (S.comap R_v.subtype)
    have hmap : (S.comap R_v.subtype).map R_v.subtype = S := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right]
      exact hS_le_R
    have h2 := Submodule.finrank_map_subtype_eq R_v (S.comap R_v.subtype)
    rw [hmap] at h2
    have hRv : Module.finrank K R_v = b := had_rank v hv_notZ₁
    omega
  have hS_eq_d : Module.finrank K S = d := by omega
  have hS_eq_D : S = D := Submodule.eq_of_le_of_finrank_eq h_ad_v_C₂u hS_eq_d
  have h_quot_eq_m : Module.finrank K (R_v ⧸ S.comap R_v.subtype) = m := by omega
  have hqvq_inj : Function.Injective q_v_quot :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_quot_eq_m.symm).mpr hqvq_surj
  have h_ker_qv_eq : LinearMap.ker q_v = C₂u := by
    apply le_antisymm _ hC₂u_le_ker_qv
    intro w hw
    rw [← Submodule.Quotient.mk_eq_zero, ← C₂u.mkQ_apply w]
    apply hqvq_inj
    rw [map_zero]
    exact hw
  have h_mem_C2u_of_ad_v_mem_D : ∀ y' : L, ⁅v, y'⁆ ∈ D → y' ∈ C₂u := by
    intro y' hy'
    rw [← h_ker_qv_eq, LinearMap.mem_ker]
    change (S.comap R_v.subtype).mkQ ⟨ad_v y', ⟨y', rfl⟩⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, hS_eq_D]
    exact hy'
  set ad_y : L →ₗ[K] L := LieAlgebra.ad K L y
  set R_y : Submodule K L := LinearMap.range ad_y
  let T : L →ₗ[K] L ⧸ D := D.mkQ.comp (ad_y.comp ad_u)
  have hkerT_le : LinearMap.ker T ≤ C₂u := by
    intro y' hy'
    rw [LinearMap.mem_ker] at hy'
    change D.mkQ ⁅y, ⁅u, y'⁆⁆ = 0 at hy'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy'
    apply h_mem_C2u_of_ad_v_mem_D
    have hy'y : ⁅y', y⁆ ∈ LieModule.lowerCentralSeries K L L 1 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y') (LieSubmodule.mem_top y)
    have hu_yy'_D : ⁅u, ⁅y', y⁆⁆ ∈ D :=
      ⟨⟨⁅y', y⁆, rfl⟩, hu_lcs1_Z₁ ⁅y', y⁆ hy'y⟩
    have hrel : ⁅v, y'⁆ = -⁅y, ⁅u, y'⁆⁆ - ⁅u, ⁅y', y⁆⁆ := by
      have hjac := jacobi_left_eq u y' y
      have h1 : ⁅⁅u, y'⁆, y⁆ = -⁅y, ⁅u, y'⁆⁆ := (lie_skew ⁅u, y'⁆ y).symm
      have h2 : ⁅⁅u, y⁆, y'⁆ = ⁅v, y'⁆ := rfl
      rw [h1, h2] at hjac
      exact eq_sub_of_add_eq hjac.symm
    rw [hrel]
    exact D.sub_mem (D.neg_mem hy') hu_yy'_D
  have hm_le_RyZ₁ : m ≤ Module.finrank K ↥(R_y ⊓ Z₁) := by
    have hT_range_le : LinearMap.range T ≤ (R_y ⊓ Z₁).map D.mkQ := by
      rintro _ ⟨y', rfl⟩
      refine ⟨⁅y, ⁅u, y'⁆⁆, ⟨⟨⁅u, y'⁆, rfl⟩, ?_⟩, rfl⟩
      have hu_y'_Z₂ : ⁅u, y'⁆ ∈ Z₂ := by
        apply hLk1_le_Z₂
        have hsucc : k - 2 + 1 = k - 1 := by omega
        rw [← hsucc]
        have hneg : ⁅y', u⁆ ∈ LieModule.lowerCentralSeries K L L (k - 2 + 1) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y') hu_lcs
        rw [← lie_skew u y']
        exact (LieModule.lowerCentralSeries K L L (k - 2 + 1)).neg_mem hneg
      exact (mem_ucs_two_iff K L ⁅u, y'⁆).mp hu_y'_Z₂ y
    have h_rkT : m ≤ Module.finrank K (LinearMap.range T) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker T
      have h2 := Submodule.finrank_quotient_add_finrank C₂u
      have h3 : Module.finrank K (LinearMap.ker T) ≤ Module.finrank K C₂u :=
        Submodule.finrank_mono hkerT_le
      omega
    have h_map_le : Module.finrank K ((R_y ⊓ Z₁).map D.mkQ) ≤ Module.finrank K ↥(R_y ⊓ Z₁) :=
      Submodule.finrank_map_le D.mkQ (R_y ⊓ Z₁)
    exact h_rkT.trans ((Submodule.finrank_mono hT_range_le).trans h_map_le)
  have hm1_le_RyZ₂ : m + 1 ≤ Module.finrank K ↥(R_y ⊓ Z₂_sub) := by
    have hlt : R_y ⊓ Z₁ < R_y ⊓ Z₂_sub := by
      refine lt_of_le_of_ne (inf_le_inf_left R_y (center_le_ucs_two K L)) ?_
      intro heq
      have hmem : ⁅y, u⁆ ∈ R_y ⊓ Z₂_sub := by
        refine ⟨⟨u, rfl⟩, ?_⟩
        change ⁅y, u⁆ ∈ Z₂
        rw [← lie_skew y u]
        exact Z₂.neg_mem hv_mem_Z₂
      rw [← heq] at hmem
      apply hv_notZ₁
      have hmem1 : ⁅y, u⁆ ∈ LieAlgebra.center K L := hmem.2
      change ⁅u, y⁆ ∈ LieAlgebra.center K L
      rw [← lie_skew u y]
      exact (LieAlgebra.center K L).neg_mem hmem1
    have hstr : Module.finrank K ↥(R_y ⊓ Z₁) < Module.finrank K ↥(R_y ⊓ Z₂_sub) :=
      Submodule.finrank_strictMono hlt
    omega
  let φ : C₂u →ₗ[K] L ⧸ Z₂_sub := Z₂_sub.mkQ.comp (ad_y.domRestrict C₂u)
  have hker_phi : LinearMap.ker φ ≤ LinearMap.ker (ad_v.domRestrict C₂u) := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    change Z₂_sub.mkQ ⁅y, w.1⁆ = 0 at hw
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
    change ⁅v, w.1⁆ = 0
    have hw_Z₁ : ⁅u, w.1⁆ ∈ LieAlgebra.center K L := w.2
    have hvw_eq : ⁅v, w.1⁆ = ⁅⁅u, w.1⁆, y⁆ + ⁅u, ⁅y, w.1⁆⁆ := jacobi_left_eq u y w.1
    rw [hvw_eq, (mem_center_iff K L).mp hw_Z₁ y, hu_comm_Z₂ ⁅y, w.1⁆ hw, add_zero]
  have hd_le_phi : d ≤ Module.finrank K (LinearMap.range φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := LinearMap.finrank_range_add_finrank_ker (ad_v.domRestrict C₂u)
    have h3 : Module.finrank K (LinearMap.ker φ) ≤
        Module.finrank K (LinearMap.ker (ad_v.domRestrict C₂u)) :=
      Submodule.finrank_mono hker_phi
    have hr_adv : LinearMap.range (ad_v.domRestrict C₂u) = S := by
      ext z
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    rw [hr_adv, hS_eq_d] at h2
    omega
  have hphi_le_quot : Module.finrank K (LinearMap.range φ) ≤
      Module.finrank K (L ⧸ Z₂_sub.comap ad_y) := by
    have h_range_le : LinearMap.range φ ≤ R_y.map Z₂_sub.mkQ := by
      rintro _ ⟨w, rfl⟩
      exact ⟨⁅y, w.1⁆, ⟨w.1, rfl⟩, rfl⟩
    have h_map_eq : R_y.map Z₂_sub.mkQ = LinearMap.range (Z₂_sub.mkQ.comp ad_y) := by
      ext z
      simp [R_y]
    have hker_comp : LinearMap.ker (Z₂_sub.mkQ.comp ad_y) = Z₂_sub.comap ad_y := by
      ext w
      simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker (Z₂_sub.mkQ.comp ad_y)
    have h2 := Submodule.finrank_quotient_add_finrank (Z₂_sub.comap ad_y)
    rw [hker_comp] at h1
    have h_eq : Module.finrank K (R_y.map Z₂_sub.mkQ) =
        Module.finrank K (L ⧸ Z₂_sub.comap ad_y) := by
      rw [h_map_eq]; omega
    exact (Submodule.finrank_mono h_range_le).trans_eq h_eq
  have h_sum_y := finrank_quot_comap_add_finrank_inf K L ad_y Z₂_sub
  have hRy : Module.finrank K R_y = b := had_rank y hy_notZ₁
  have hRy_eq : Module.finrank K R_y = Module.finrank K (LinearMap.range ad_y) := rfl
  have hRyZ₂_eq : Module.finrank K ↥(R_y ⊓ Z₂_sub) =
      Module.finrank K ↥(LinearMap.range ad_y ⊓ Z₂_sub) := rfl
  omega

/-- **Barnea--Isaacs (2003), Theorem B** (arbitrary field): if $L$ is a finite-dimensional
nilpotent Lie algebra over an arbitrary field $K$ such that all non-central elements have
centralizers of the same dimension, then `[L, [L, [L, L]]] = 0` (nilpotency class at most $3$). -/
theorem lowerCentralSeries_three_eq_bot_of_constant_centralizer_finrank
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    (hconst : ∀ x y : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
      Module.finrank K (centralizerElem K L x) = Module.finrank K (centralizerElem K L y)) :
    LieModule.lowerCentralSeries K L L 3 = ⊥ := by
  by_contra h3
  exact exists_contradiction_of_lcs_three_ne_bot K L hconst h3

/-- **Barnea--Isaacs (2003), Theorem B** (nilpotency-length form): under
`lowerCentralSeries_three_eq_bot_of_constant_centralizer_finrank`,
`LieModule.nilpotencyLength L L ≤ 3`. -/
theorem nilpotencyLength_le_three_of_constant_centralizer_finrank
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    (hconst : ∀ x y : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
      Module.finrank K (centralizerElem K L x) = Module.finrank K (centralizerElem K L y)) :
    LieModule.nilpotencyLength L L ≤ 3 := by
  have h3 := lowerCentralSeries_three_eq_bot_of_constant_centralizer_finrank K L hconst
  have h3z : LieModule.lowerCentralSeries ℤ L L 3 = ⊥ := by
    rw [LieSubmodule.eq_bot_iff]
    intro w hw
    have hwk : w ∈ (LieModule.lowerCentralSeries K L L 3 : Set L) := by
      rw [LieModule.coe_lowerCentralSeries_eq_int K L L 3]
      exact hw
    rw [h3] at hwk
    simpa only [SetLike.mem_coe, LieSubmodule.mem_bot] using hwk
  exact Nat.sInf_le h3z

end BarneaIsaacsTheoremB

section Theorem29

variable (K : Type*) (L : Type*) [Field K] [Finite K] [LieRing L] [LieAlgebra K L]

/-- **Theorem 2.9** (`main.tex:302-307`): if $L$ is a
finite-dimensional nilpotent Lie algebra over a finite field $K$ whose non-commuting graph
$\Gamma_L$ is regular, then `[L, [L, [L, L]]] = 0`. -/
theorem lowerCentralSeries_three_eq_bot_of_isRegular_nonCommutingGraph
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    [DecidableRel (nonCommutingGraph K L).Adj]
    (hreg : ∃ d : ℕ, (nonCommutingGraph K L).IsRegularOfDegree d) :
    LieModule.lowerCentralSeries K L L 3 = ⊥ := by
  have hconst := (isRegular_nonCommutingGraph_iff K L).mp hreg
  exact lowerCentralSeries_three_eq_bot_of_constant_centralizer_finrank K L hconst

/-- **Theorem 2.9** (nilpotency-length form, `main.tex:302-307`): if $L$ is a finite-dimensional
nilpotent Lie algebra over a finite field $K$ whose non-commuting graph $\Gamma_L$ is regular,
then the nilpotency class of $L$ is at most $3$. -/
theorem nilpotencyLength_le_three_of_isRegular_nonCommutingGraph
    [FiniteDimensional K L] [LieRing.IsNilpotent L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    [DecidableRel (nonCommutingGraph K L).Adj]
    (hreg : ∃ d : ℕ, (nonCommutingGraph K L).IsRegularOfDegree d) :
    LieModule.nilpotencyLength L L ≤ 3 := by
  have hconst := (isRegular_nonCommutingGraph_iff K L).mp hreg
  exact nilpotencyLength_le_three_of_constant_centralizer_finrank K L hconst

/-- Joint non-vacuity sanity check for Theorem 2.9: the $3$-dimensional Heisenberg Lie algebra
$\mathfrak{h}_3(\mathbb{F}_2)$ is finite-dimensional, non-abelian, nilpotent, has a regular
non-commuting graph, and satisfies `nilpotencyLength ≤ 3`. -/
theorem exists_nonAbelian_nilpotent_isRegular_nonCommutingGraph :
    ∃ (instL : (nonCommutingGraph (ZMod 2) (TauCeti.heisenberg (ZMod 2))).LocallyFinite)
      (d : ℕ),
      ¬ IsLieAbelian (TauCeti.heisenberg (ZMod 2)) ∧
        LieRing.IsNilpotent (TauCeti.heisenberg (ZMod 2)) ∧
        @SimpleGraph.IsRegularOfDegree _
          (nonCommutingGraph (ZMod 2) (TauCeti.heisenberg (ZMod 2))) instL d ∧
        LieModule.nilpotencyLength
          (TauCeti.heisenberg (ZMod 2)) (TauCeti.heisenberg (ZMod 2)) ≤ 3 := by
  let K := ZMod 2
  let L := TauCeti.heisenberg K
  have hfd : FiniteDimensional K L := inferInstance
  have hnil : LieRing.IsNilpotent (TauCeti.heisenberg K) := inferInstance
  have hna : ¬ IsLieAbelian (TauCeti.heisenberg K) := TauCeti.not_isLieAbelian_heisenberg K
  have hfinQ : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  let instF : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  let instD : DecidableRel (nonCommutingGraph K L).Adj := Classical.decRel _
  have hconst : ∀ x y : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
      Module.finrank K (centralizerElem K L x) = Module.finrank K (centralizerElem K L y) := by
    have h1 : ∀ w : L, w ∉ LieAlgebra.center K L →
        Module.finrank K (LinearMap.range (LieAlgebra.ad K L w)) = 1 := by
      intro w hwZ
      have hrng_le : LinearMap.range (LieAlgebra.ad K L w) ≤
          Submodule.span K ({TauCeti.heisenbergZ K} : Set L) := by
        rintro _ ⟨u, rfl⟩
        rw [LieAlgebra.ad_apply, TauCeti.lie_eq_smul_heisenbergZ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hrng_ne : LinearMap.range (LieAlgebra.ad K L w) ≠ ⊥ := by
        intro hbot
        apply hwZ
        rw [mem_center_iff]
        intro u
        have hu : LieAlgebra.ad K L w u ∈ (⊥ : Submodule K L) := hbot ▸ ⟨u, rfl⟩
        exact (Submodule.mem_bot K).mp hu
      have hspan_eq : Module.finrank K (Submodule.span K ({TauCeti.heisenbergZ K} : Set L)) = 1 :=
        finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := K))
      have hrng_nt : Nontrivial (LinearMap.range (LieAlgebra.ad K L w)) :=
        Submodule.nontrivial_iff_ne_bot.mpr hrng_ne
      have hrng_pos : 0 < Module.finrank K (LinearMap.range (LieAlgebra.ad K L w)) :=
        Module.finrank_pos_iff.mpr hrng_nt
      have hrng_le1 : Module.finrank K (LinearMap.range (LieAlgebra.ad K L w)) ≤ 1 :=
        (Submodule.finrank_mono hrng_le).trans_eq hspan_eq
      omega
    intro x y hx hy
    have hsum_x := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad K L x)
    have hsum_y := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad K L y)
    have hker_x : LinearMap.ker (LieAlgebra.ad K L x) = (centralizerElem K L x).toSubmodule := by
      ext w
      rw [LinearMap.mem_ker, LieAlgebra.ad_apply, LieSubalgebra.mem_toSubmodule,
        mem_centralizerElem, ← lie_skew, neg_eq_zero]
    have hker_y : LinearMap.ker (LieAlgebra.ad K L y) = (centralizerElem K L y).toSubmodule := by
      ext w
      rw [LinearMap.mem_ker, LieAlgebra.ad_apply, LieSubalgebra.mem_toSubmodule,
        mem_centralizerElem, ← lie_skew, neg_eq_zero]
    rw [hker_x, h1 x hx] at hsum_x
    rw [hker_y, h1 y hy] at hsum_y
    change 1 + Module.finrank K (centralizerElem K L x) = Module.finrank K L at hsum_x
    change 1 + Module.finrank K (centralizerElem K L y) = Module.finrank K L at hsum_y
    omega
  obtain ⟨d, hd⟩ := (isRegular_nonCommutingGraph_iff K L).mpr hconst
  refine ⟨inferInstance, d, hna, hnil, hd, ?_⟩
  exact nilpotencyLength_le_three_of_isRegular_nonCommutingGraph K L ⟨d, hd⟩

end Theorem29

end Papers.arxiv_2505_00726

end
