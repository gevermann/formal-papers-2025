module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Sarkar, Kalyan Hansda, Makhan Maji,
   "Linear Codes Derived from the Structure of Unit Graphs Over $\mathbb{Z}_n$",
   arXiv:2503.03421 (v1), https://arxiv.org/abs/2503.03421. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnitGraph
public import PaperLib.InformationTheory.Coding.GraphIncidence

import Papers.arxiv_2503_03421.Preliminaries
import Papers.arxiv_2503_03421.Structure
import Papers.arxiv_2503_03421.BinaryCodes
import Papers.arxiv_2503_03421.QaryCodes
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Unconditional Resolution of the Jain–Reddy–Shaikh Conjectures for $G(\mathbb{Z}_n)$

This module formalizes the unconditional resolutions of Conjecture 2.1 and Conjecture 2.2
(originally posed by Jain, Reddy, and Shaikh, 2023) proved in Section 2 of Sarkar, Hansda, and
Maji, *"Linear Codes Derived from the Structure of Unit Graphs Over $\mathbb{Z}_n$"*
(`arXiv:2503.03421v1`) for every positive integer $n \ge 1$ (`[NeZero n]`):

1. **Conjecture 2.1 (`connected_unitGraph_zmod` and diameter/edge-connectivity bounds)**:
   * $G(\mathbb{Z}_n)$ is connected for every $n \ge 1$.
   * If $2 \in U(\mathbb{Z}_n)$ ($n$ odd), then $\mathrm{diam}(G(\mathbb{Z}_n)) \le 2$, and
     for $n \ge 2$ the edge connectivity is $\lambda(G(\mathbb{Z}_n)) = \phi(n) - 1$.
   * If $2 \in N_U(\mathbb{Z}_n)$ ($n$ even), then $\mathrm{diam}(G(\mathbb{Z}_n)) \le 3$ and
     $\lambda(G(\mathbb{Z}_n)) = \phi(n)$.
2. **Conjecture 2.2 (`card_edgeSet_unitGraph_zmod_*`, `finrank_*`, `hammingMinDist_*`)**:
   * If $2 \in U(\mathbb{Z}_n)$, the binary primal incidence code $C_2(H)$ of $G(\mathbb{Z}_n)$
     has parameters $[(n - 1)\phi(n)/2,\; n - 1,\; \phi(n) - 1]_2$.
   * If $2 \in N_U(\mathbb{Z}_n)$, for every field $F$ (in particular $\mathbb{F}_q$ for any odd
     prime $q$), the $F$-linear primal incidence code $C_q(H)$ of $G(\mathbb{Z}_n)$ has
     parameters $[n\phi(n)/2,\; n - 1,\; \phi(n)]_q$.

Each result is proved unconditionally under standard Lean axioms by factoring $n \ge 1$ into
prime powers, applying the Chinese Remainder Theorem graph isomorphisms
`unitGraphZModEquivPiPrimePow` and `unitGraphZModEquivPiOddProdTwoPow`, and transporting the
structural and coding invariants from `Structure`, `BinaryCodes`, and `QaryCodes`.
-/

namespace Papers.arxiv_2503_03421

open SimpleGraph Matrix Submodule

public section

section GraphIsoTransfer

private lemma ediam_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ediam = H.ediam := by
  simp only [SimpleGraph.ediam, SimpleGraph.eccent]
  rw [← e.surjective.iSup_comp]
  refine iSup_congr fun u ↦ ?_
  rw [← e.surjective.iSup_comp]
  exact iSup_congr fun v ↦ (e.edist_eq u v).symm

private def deleteEdgesIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Set (Sym2 V)) :
    G.deleteEdges s ≃g H.deleteEdges (Sym2.map e '' s) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [RelIso.coe_fn_toEquiv, SimpleGraph.deleteEdges_adj, e.map_rel_iff,
      Set.mem_image]
    refine ⟨fun ⟨hadj, hnot⟩ ↦ ⟨hadj, fun hmem ↦ hnot ⟨s(a, b), hmem, rfl⟩⟩,
      fun ⟨hadj, hnot⟩ ↦ ⟨hadj, ?_⟩⟩
    rintro ⟨x, hx, hxeq⟩
    have hx' : x = s(a, b) := (Sym2.map.injective e.injective) hxeq
    exact hnot (hx' ▸ hx)

private lemma isEdgeConnected_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ∞) : G.IsEdgeConnected k ↔ H.IsEdgeConnected k := by
  refine ⟨fun hG u v s hs ↦ ?_, fun hH u v s hs ↦ ?_⟩
  · have hs' : (Sym2.map e.symm '' s).encard < k :=
      ((Sym2.map.injective e.symm.injective).encard_image s).symm ▸ hs
    have hpre : (G.deleteEdges (Sym2.map e.symm '' s)).Preconnected := fun a b ↦ hG a b hs'
    have hiso : G.deleteEdges (Sym2.map e.symm '' s) ≃g H.deleteEdges s := by
      have himg : Sym2.map e '' (Sym2.map e.symm '' s) = s := by
        ext x
        induction x using Sym2.ind with
        | _ a b =>
          simp only [Set.mem_image]
          refine ⟨?_, fun hx ↦ ⟨s(e.symm a, e.symm b), ⟨s(a, b), hx, rfl⟩, ?_⟩⟩
          · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
            induction y using Sym2.ind with
            | _ c d =>
              change s(e (e.symm c), e (e.symm d)) = s(a, b) at heq
              simp only [e.apply_symm_apply] at heq
              exact heq ▸ hy
          · change s(e (e.symm a), e (e.symm b)) = s(a, b)
            simp only [e.apply_symm_apply]
      have hdel : H.deleteEdges (Sym2.map e '' (Sym2.map e.symm '' s)) = H.deleteEdges s :=
        congrArg H.deleteEdges himg
      exact hdel ▸ deleteEdgesIso e (Sym2.map e.symm '' s)
    exact hiso.preconnected_iff.mp hpre u v
  · have hs' : (Sym2.map e '' s).encard < k :=
      ((Sym2.map.injective e.injective).encard_image s).symm ▸ hs
    have hpre : (H.deleteEdges (Sym2.map e '' s)).Preconnected := fun a b ↦ hH a b hs'
    exact (deleteEdgesIso e s).preconnected_iff.mpr hpre u v

private lemma edgeConnectivity_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeConnectivity = H.edgeConnectivity :=
  le_antisymm
    (isEdgeConnected_iff_le_edgeConnectivity.mp
      ((isEdgeConnected_iff_of_iso e _).mp (isEdgeConnected_iff_le_edgeConnectivity.mpr le_rfl)))
    (isEdgeConnected_iff_le_edgeConnectivity.mp
      ((isEdgeConnected_iff_of_iso e.symm _).mp
        (isEdgeConnected_iff_le_edgeConnectivity.mpr le_rfl)))

private def edgeFinsetEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) [Fintype G.edgeSet] [Fintype H.edgeSet] :
    G.edgeFinset ≃ H.edgeFinset where
  toFun x := ⟨Sym2.map e x.1, by
    rcases x with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hz ⊢
      exact e.map_rel_iff.mpr hz⟩
  invFun y := ⟨Sym2.map e.symm y.1, by
    rcases y with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hz ⊢
      exact e.symm.map_rel_iff.mpr hz⟩
  left_inv x := by
    ext1
    rcases x with ⟨z, _⟩
    induction z using Sym2.ind with
    | _ a b =>
      change s(e.symm (e a), e.symm (e b)) = s(a, b)
      simp [e.symm_apply_apply]
  right_inv y := by
    ext1
    rcases y with ⟨z, _⟩
    induction z using Sym2.ind with
    | _ a b =>
      change s(e (e.symm a), e (e.symm b)) = s(a, b)
      simp [e.apply_symm_apply]

private noncomputable def edgeIncCoordEquiv (F : Type*) [Field F]
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    (G.edgeFinset → F) ≃ₗ[F] (H.edgeFinset → F) :=
  LinearEquiv.piCongrLeft' F (fun _ ↦ F) (edgeFinsetEquiv e)

private lemma edgeIncCoordEquiv_apply (F : Type*) [Field F]
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (x : G.edgeFinset → F) (f : H.edgeFinset) :
    edgeIncCoordEquiv F e x f = x ((edgeFinsetEquiv e).symm f) :=
  rfl

private lemma mem_edgeFinsetEquiv_symm_iff
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (v : V) (f : H.edgeFinset) :
    v ∈ (((edgeFinsetEquiv e).symm f : G.edgeFinset) : Sym2 V) ↔
      e v ∈ (f : Sym2 W) := by
  rcases f with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
    change v ∈ s(e.symm a, e.symm b) ↔ e v ∈ s(a, b)
    rw [Sym2.mem_iff, Sym2.mem_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact Or.inl (e.apply_symm_apply a)
      · exact Or.inr (e.apply_symm_apply b)
    · rintro (hv | hv)
      · exact Or.inl (e.injective (hv.trans (e.apply_symm_apply a).symm))
      · exact Or.inr (e.injective (hv.trans (e.apply_symm_apply b).symm))

private lemma edgeIncCoordEquiv_row (F : Type*) [Field F]
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [DecidableEq V] [DecidableEq W] [Fintype G.edgeSet] [Fintype H.edgeSet] (v : V) :
    edgeIncCoordEquiv F e (G.edgeIncMatrix F v) = H.edgeIncMatrix F (e v) := by
  ext f
  rw [edgeIncCoordEquiv_apply, SimpleGraph.edgeIncMatrix_apply, SimpleGraph.edgeIncMatrix_apply]
  by_cases h : e v ∈ (f : Sym2 W)
  · have h' : v ∈ (((edgeFinsetEquiv e).symm f : G.edgeFinset) : Sym2 V) :=
      (mem_edgeFinsetEquiv_symm_iff e v f).mpr h
    simp only [h', h, ↓reduceIte]
  · have h' : v ∉ (((edgeFinsetEquiv e).symm f : G.edgeFinset) : Sym2 V) :=
      fun hm ↦ h ((mem_edgeFinsetEquiv_symm_iff e v f).mp hm)
    simp only [h', h, ↓reduceIte]

private lemma map_incidenceCode_of_iso (F : Type*) [Field F]
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    Submodule.map (edgeIncCoordEquiv F e).toLinearMap (G.incidenceCode F) =
      H.incidenceCode F := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [SimpleGraph.incidenceCode_eq_generatedBy, SimpleGraph.incidenceCode_eq_generatedBy]
  ext y
  simp only [Submodule.mem_map, Matrix.mem_generatedBy_iff, LinearEquiv.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨fun w ↦ x (e.symm w), ?_⟩
    rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, map_sum]
    refine (e.toEquiv.sum_comp fun w ↦ x (e.symm w) • H.edgeIncMatrix F w).symm.trans ?_
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, edgeIncCoordEquiv_row F e v, RelIso.coe_fn_toEquiv, e.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨Matrix.vecMul (fun v ↦ x (e v)) (G.edgeIncMatrix F), ⟨fun v ↦ x (e v), rfl⟩, ?_⟩
    rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, map_sum]
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans
      (e.toEquiv.sum_comp fun w ↦ x w • H.edgeIncMatrix F w)
    rw [map_smul, edgeIncCoordEquiv_row F e v, RelIso.coe_fn_toEquiv]

private lemma finrank_incidenceCode_eq_of_iso.{u} (F : Type*) [Field F]
    {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    Module.finrank F (G.incidenceCode F) =
      Module.finrank F (H.incidenceCode F) := by
  rw [← map_incidenceCode_of_iso F e]
  exact ((edgeIncCoordEquiv F e).submoduleMap (G.incidenceCode F)).finrank_eq

private lemma hammingDist_edgeIncCoordEquiv (F : Type*) [Field F] [DecidableEq F]
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Fintype G.edgeSet] [Fintype H.edgeSet] (x y : G.edgeFinset → F) :
    hammingDist (edgeIncCoordEquiv F e x) (edgeIncCoordEquiv F e y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun f _ ↦ (edgeFinsetEquiv e).symm f)
    (fun f hf ↦ by
      rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _,
        show x ((edgeFinsetEquiv e).symm f) ≠ y ((edgeFinsetEquiv e).symm f) from hf.2⟩)
    (fun f₁ _ f₂ _ h ↦ (edgeFinsetEquiv e).symm.injective h)
    (fun g hg ↦ ⟨edgeFinsetEquiv e g, ?_, (edgeFinsetEquiv e).symm_apply_apply g⟩)
  rw [Finset.mem_filter] at hg ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hg' : x g ≠ y g := hg.2
  have hgoal :
      x ((edgeFinsetEquiv e).symm (edgeFinsetEquiv e g)) ≠
        y ((edgeFinsetEquiv e).symm (edgeFinsetEquiv e g)) := by
    rw [(edgeFinsetEquiv e).symm_apply_apply]
    exact hg'
  exact hgoal

private lemma hammingMinDist_incidenceCode_eq_of_iso (F : Type*) [Field F]
    [DecidableEq F] {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    [Finite V] [Finite W] [DecidableEq V] [DecidableEq W]
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    Set.hammingMinDist
        ((G.incidenceCode F : Submodule F (G.edgeFinset → F)) :
          Set (G.edgeFinset → F)) =
      Set.hammingMinDist
        ((H.incidenceCode F : Submodule F (H.edgeFinset → F)) :
          Set (H.edgeFinset → F)) := by
  rw [← map_incidenceCode_of_iso F e, Set.hammingMinDist_def, Set.hammingMinDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    refine ⟨edgeIncCoordEquiv F e x, ⟨x, hx, rfl⟩, edgeIncCoordEquiv F e y, ⟨y, hy, rfl⟩, ?_, ?_⟩
    · exact fun h ↦ hxy ((edgeIncCoordEquiv F e).injective h)
    · rw [hammingDist_edgeIncCoordEquiv, hd]
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hd⟩
    refine ⟨x, hx, y, hy, fun h ↦ hxy (congrArg _ h), ?_⟩
    rw [← hammingDist_edgeIncCoordEquiv F e, hd]

end GraphIsoTransfer

section ParityAndTotient

private lemma isUnit_two_zmod_iff_odd {n : ℕ} :
    IsUnit (2 : ZMod n) ↔ Odd n := by
  have hcast : (2 : ZMod n) = ((2 : ℕ) : ZMod n) := Nat.cast_ofNat
  rw [hcast, ZMod.isUnit_iff_coprime, Nat.coprime_two_left]

private lemma not_isUnit_two_zmod_iff_even {n : ℕ} :
    ¬ IsUnit (2 : ZMod n) ↔ Even n := by
  rw [isUnit_two_zmod_iff_odd, Nat.not_odd_iff_even]

private def unitsPiEquiv {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)] :
    (∀ i, M i)ˣ ≃ ∀ i, (M i)ˣ where
  toFun u i :=
    { val := u.val i
      inv := u.inv i
      val_inv := congrFun u.val_inv i
      inv_val := congrFun u.inv_val i }
  invFun f :=
    { val := fun i ↦ (f i).val
      inv := fun i ↦ (f i).inv
      val_inv := funext fun i ↦ (f i).val_inv
      inv_val := funext fun i ↦ (f i).inv_val }
  left_inv _ := Units.ext rfl
  right_inv _ := funext fun _ ↦ Units.ext rfl

private lemma totient_eq_prod_prime_pow {r : ℕ} {p m : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    (∏ i, p i ^ m i).totient = ∏ i, (p i ^ m i).totient := by
  have hne : ∏ i, p i ^ m i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) (hp i).ne_zero
  have : NeZero (∏ i, p i ^ m i) := ⟨hne⟩
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).ne_zero⟩
  let e := zmodEquivPiPrimePow (n := m) hp hpair
  calc
    (∏ i, p i ^ m i).totient = Fintype.card (ZMod (∏ i, p i ^ m i))ˣ :=
      (ZMod.card_units_eq_totient _).symm
    _ = Fintype.card (∀ i, ZMod (p i ^ m i))ˣ :=
      Fintype.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv
    _ = Fintype.card (∀ i, (ZMod (p i ^ m i))ˣ) :=
      Fintype.card_congr (unitsPiEquiv _)
    _ = ∏ i, Fintype.card (ZMod (p i ^ m i))ˣ := Fintype.card_pi
    _ = ∏ i, (p i ^ m i).totient :=
      Finset.prod_congr rfl fun i _ ↦ ZMod.card_units_eq_totient _

private lemma totient_eq_prod_odd_mul_two_pow {r : ℕ} {p m : Fin r → ℕ} {k : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hk : 1 ≤ k) :
    ((∏ i, p i ^ m i) * 2 ^ k).totient = (∏ i, (p i ^ m i).totient) * 2 ^ (k - 1) := by
  have hne1 : ∏ i, p i ^ m i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) (hp i).1.ne_zero
  have hne2 : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have : NeZero ((∏ i, p i ^ m i) * 2 ^ k) := ⟨mul_ne_zero hne1 hne2⟩
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  have : NeZero (2 ^ k) := ⟨hne2⟩
  let e := zmodEquivPiOddProdTwoPow (n := m) (m := k) hp hpair
  calc
    ((∏ i, p i ^ m i) * 2 ^ k).totient
        = Fintype.card (ZMod ((∏ i, p i ^ m i) * 2 ^ k))ˣ :=
          (ZMod.card_units_eq_totient _).symm
    _ = Fintype.card ((∀ i, ZMod (p i ^ m i)) × ZMod (2 ^ k))ˣ :=
        Fintype.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv
    _ = Fintype.card ((∀ i, ZMod (p i ^ m i))ˣ × (ZMod (2 ^ k))ˣ) :=
        Fintype.card_congr MulEquiv.prodUnits.toEquiv
    _ = Fintype.card (∀ i, ZMod (p i ^ m i))ˣ * Fintype.card (ZMod (2 ^ k))ˣ :=
        Fintype.card_prod _ _
    _ = Fintype.card (∀ i, (ZMod (p i ^ m i))ˣ) * (2 ^ k).totient := by
        rw [Fintype.card_congr (unitsPiEquiv _), ZMod.card_units_eq_totient]
    _ = (∏ i, (p i ^ m i).totient) * (2 ^ (k - 1) * (2 - 1)) := by
        rw [Fintype.card_pi, Nat.totient_prime_pow Nat.prime_two hk]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ ZMod.card_units_eq_totient _
    _ = (∏ i, (p i ^ m i).totient) * 2 ^ (k - 1) := by simp

end ParityAndTotient

section ConjectureOne

/-- Conjecture 2.1 (connectivity): for every positive integer `n ≥ 1` (`[NeZero n]`), the unit
graph `unitGraph (ZMod n)` is connected. -/
theorem connected_unitGraph_zmod {n : ℕ} [NeZero n] :
    (unitGraph (ZMod n)).Connected := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨r, p, m, k, hk, hp, hm, hpair, hneq⟩ :=
      exists_odd_even_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) heven
    subst hneq
    have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
    exact (unitGraphZModEquivPiOddProdTwoPow (n := m) (m := k) hp hpair).connected_iff.mpr
      (connected_unitGraph_pi_odd_prod_two_pow hp hm hk)
  · obtain ⟨r, p, m, hp, hm, hpair, hneq⟩ :=
      exists_odd_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) hodd
    subst hneq
    have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
    by_cases hr : r = 0
    · subst hr
      have hprod1 : (∏ i : Fin 0, p i ^ m i) = 1 := Finset.prod_empty
      have : Subsingleton (ZMod (∏ i : Fin 0, p i ^ m i)) := by
        rw [hprod1]
        infer_instance
      exact Connected.mk fun u v ↦ Subsingleton.elim u v ▸ Reachable.rfl
    · exact (unitGraphZModEquivPiPrimePow (n := m) (fun i ↦ (hp i).1) hpair).connected_iff.mpr
        (connected_unitGraph_pi_odd_prime_pow (Nat.one_le_iff_ne_zero.mpr hr) hp hm)

/-- Conjecture 2.1(1) (extended diameter): if `2 ∈ U(ℤ_n)` (`n ≥ 1` odd), then
`ediam (unitGraph (ZMod n)) ≤ 2`. -/
theorem ediam_unitGraph_zmod_le_two_of_isUnit_two {n : ℕ} [NeZero n]
    (h2 : IsUnit (2 : ZMod n)) :
    (unitGraph (ZMod n)).ediam ≤ 2 := by
  have hodd : Odd n := isUnit_two_zmod_iff_odd.mp h2
  obtain ⟨r, p, m, hp, hm, hpair, hneq⟩ :=
    exists_odd_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) hodd
  subst hneq
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  rw [ediam_eq_of_iso (unitGraphZModEquivPiPrimePow (n := m) (fun i ↦ (hp i).1) hpair)]
  by_cases hr : r = 0
  · subst hr
    have : Subsingleton (∀ i : Fin 0, ZMod (p i ^ m i)) := inferInstance
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [Subsingleton.elim u v, edist_self]
    exact zero_le
  · exact ediam_unitGraph_pi_odd_prime_pow_le_two (Nat.one_le_iff_ne_zero.mpr hr) hp hm

/-- Conjecture 2.1(1) (diameter): if `2 ∈ U(ℤ_n)` (`n ≥ 1` odd), then
`diam (unitGraph (ZMod n)) ≤ 2`. -/
theorem diam_unitGraph_zmod_le_two_of_isUnit_two {n : ℕ} [NeZero n]
    (h2 : IsUnit (2 : ZMod n)) :
    (unitGraph (ZMod n)).diam ≤ 2 := by
  have hed_ne : (unitGraph (ZMod n)).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp connected_unitGraph_zmod
  have hcast : ((unitGraph (ZMod n)).diam : ℕ∞) ≤ (2 : ℕ) := by
    rw [natCast_diam_eq_ediam_iff.mpr hed_ne]
    exact ediam_unitGraph_zmod_le_two_of_isUnit_two h2
  exact Nat.cast_le.mp hcast

/-- Edge connectivity in the `2 ∈ U(ℤ_n)` regime: for `n ≥ 2` with `2 ∈ U(ℤ_n)`,
`edgeConnectivity (unitGraph (ZMod n)) = φ(n) - 1`. -/
theorem edgeConnectivity_unitGraph_zmod_of_isUnit_two {n : ℕ} (hn : 2 ≤ n)
    (h2 : IsUnit (2 : ZMod n)) :
    (unitGraph (ZMod n)).edgeConnectivity = ((n.totient - 1 : ℕ) : ℕ∞) := by
  have : NeZero n := ⟨by omega⟩
  have hodd : Odd n := isUnit_two_zmod_iff_odd.mp h2
  obtain ⟨r, p, m, hp, hm, hpair, hneq⟩ :=
    exists_odd_prime_pow_factorization (by omega) hodd
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hneq
    omega
  subst hneq
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  rw [edgeConnectivity_eq_of_iso
      (unitGraphZModEquivPiPrimePow (n := m) (fun i ↦ (hp i).1) hpair),
    edgeConnectivity_unitGraph_pi_odd_prime_pow hr hp hm,
    totient_eq_prod_prime_pow (fun i ↦ (hp i).1) hpair]

/-- Conjecture 2.1(2) (extended diameter): if `2 ∈ N_U(ℤ_n)` (`n ≥ 2` even), then
`ediam (unitGraph (ZMod n)) ≤ 3`. -/
theorem ediam_unitGraph_zmod_le_three_of_not_isUnit_two {n : ℕ} [NeZero n]
    (h2 : ¬ IsUnit (2 : ZMod n)) :
    (unitGraph (ZMod n)).ediam ≤ 3 := by
  have heven : Even n := not_isUnit_two_zmod_iff_even.mp h2
  obtain ⟨r, p, m, k, hk, hp, hm, hpair, hneq⟩ :=
    exists_odd_even_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) heven
  subst hneq
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  rw [ediam_eq_of_iso (unitGraphZModEquivPiOddProdTwoPow (n := m) (m := k) hp hpair)]
  exact ediam_unitGraph_pi_odd_prod_two_pow_le_three hp hm hk

/-- Conjecture 2.1(2) (diameter): if `2 ∈ N_U(ℤ_n)` (`n ≥ 2` even), then
`diam (unitGraph (ZMod n)) ≤ 3`. -/
theorem diam_unitGraph_zmod_le_three_of_not_isUnit_two {n : ℕ} [NeZero n]
    (h2 : ¬ IsUnit (2 : ZMod n)) :
    (unitGraph (ZMod n)).diam ≤ 3 := by
  have hed_ne : (unitGraph (ZMod n)).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp connected_unitGraph_zmod
  have hcast : ((unitGraph (ZMod n)).diam : ℕ∞) ≤ (3 : ℕ) := by
    rw [natCast_diam_eq_ediam_iff.mpr hed_ne]
    exact ediam_unitGraph_zmod_le_three_of_not_isUnit_two h2
  exact Nat.cast_le.mp hcast

/-- Edge connectivity in the `2 ∈ N_U(ℤ_n)` regime: for `n ≥ 1` with `2 ∈ N_U(ℤ_n)`,
`edgeConnectivity (unitGraph (ZMod n)) = φ(n)`. -/
theorem edgeConnectivity_unitGraph_zmod_of_not_isUnit_two {n : ℕ} [NeZero n]
    (h2 : ¬ IsUnit (2 : ZMod n)) :
    (unitGraph (ZMod n)).edgeConnectivity = (n.totient : ℕ∞) := by
  have heven : Even n := not_isUnit_two_zmod_iff_even.mp h2
  obtain ⟨r, p, m, k, hk, hp, hm, hpair, hneq⟩ :=
    exists_odd_even_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) heven
  subst hneq
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  rw [edgeConnectivity_eq_of_iso
      (unitGraphZModEquivPiOddProdTwoPow (n := m) (m := k) hp hpair),
    edgeConnectivity_unitGraph_pi_odd_prod_two_pow hp hm hk,
    totient_eq_prod_odd_mul_two_pow hp hpair hk, mul_comm]

end ConjectureOne

section ConjectureTwo

/-- Conjecture 2.2(1) (code length): if `2 ∈ U(ℤ_n)` (`n ≥ 1` odd), the edge count of
`unitGraph (ZMod n)` equals `(n - 1) * φ(n) / 2`. -/
theorem card_edgeSet_unitGraph_zmod_of_isUnit_two {n : ℕ} [NeZero n]
    (h2 : IsUnit (2 : ZMod n)) :
    Fintype.card (unitGraph (ZMod n)).edgeSet = (n - 1) * n.totient / 2 := by
  have hodd : Odd n := isUnit_two_zmod_iff_odd.mp h2
  obtain ⟨r, p, m, hp, _, hpair, hneq⟩ :=
    exists_odd_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) hodd
  subst hneq
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  classical
  rw [Fintype.card_congr
      (unitGraphZModEquivPiPrimePow (n := m) (fun i ↦ (hp i).1) hpair).mapEdgeSet,
    card_edgeSet_unitGraph_pi_odd_prime_pow hp,
    totient_eq_prod_prime_pow (fun i ↦ (hp i).1) hpair]

/-- Conjecture 2.2(1) (dimension): if `2 ∈ U(ℤ_n)` (`n ≥ 1` odd), the binary primal incidence
code generated by the incidence matrix of `unitGraph (ZMod n)` has dimension `n - 1`. -/
theorem finrank_binaryCode_unitGraph_zmod_of_isUnit_two {n : ℕ} [NeZero n]
    (_h2 : IsUnit (2 : ZMod n)) :
    Module.finrank (ZMod 2)
        ((unitGraph (ZMod n)).incidenceCode (ZMod 2)) =
      n - 1 := by
  rw [finrank_incidenceCode_of_char_two _ (connected_unitGraph_zmod (n := n)) (ZMod 2),
    ZMod.card]

/-- Conjecture 2.2(1) (minimum Hamming distance): if `2 ∈ U(ℤ_n)` (`n ≥ 1` odd), the binary
primal incidence code of `unitGraph (ZMod n)` has minimum Hamming distance `φ(n) - 1`. -/
theorem hammingMinDist_binaryCode_unitGraph_zmod_of_isUnit_two {n : ℕ} [NeZero n]
    (h2 : IsUnit (2 : ZMod n)) :
    Set.hammingMinDist
        (((unitGraph (ZMod n)).incidenceCode (ZMod 2) :
            TauCeti.LinearCode (ZMod 2) _) :
          Set ((unitGraph (ZMod n)).edgeFinset → ZMod 2)) =
      n.totient - 1 := by
  have hodd : Odd n := isUnit_two_zmod_iff_odd.mp h2
  obtain ⟨r, p, m, hp, hm, hpair, hneq⟩ :=
    exists_odd_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) hodd
  subst hneq
  have : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  classical
  rw [hammingMinDist_incidenceCode_eq_of_iso (ZMod 2)
      (unitGraphZModEquivPiPrimePow (n := m) (fun i ↦ (hp i).1) hpair),
    totient_eq_prod_prime_pow (fun i ↦ (hp i).1) hpair]
  by_cases hr : r = 0
  · subst hr
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.sub_self]
    have hbot :
        (unitGraph (∀ i : Fin 0, ZMod (p i ^ m i))).incidenceCode (ZMod 2) = ⊥ := by
      rw [eq_bot_iff]
      intro x _
      ext e
      rcases e with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
        exact False.elim (hz.ne (Subsingleton.elim a b))
    rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]
  · exact hammingMinDist_binaryCode_unitGraph_pi_odd_prime_pow
      (Nat.one_le_iff_ne_zero.mpr hr) hp hm

private lemma card_edgeSet_unitGraph_zmod_odd_mul_two_pow {r : ℕ} {p m : Fin r → ℕ} {k : ℕ}
    [∀ i, NeZero (p i ^ m i)] [NeZero (2 ^ k)] [NeZero ((∏ i, p i ^ m i) * 2 ^ k)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hk : 1 ≤ k) :
    Fintype.card (unitGraph (ZMod ((∏ i, p i ^ m i) * 2 ^ k))).edgeSet =
      (∏ i, p i ^ m i) * 2 ^ k * ((∏ i, p i ^ m i) * 2 ^ k).totient / 2 := by
  classical
  have hfin : Fintype (unitGraph (((i : Fin r) → ZMod (p i ^ m i)) × ZMod (2 ^ k))).edgeSet :=
    Fintype.ofFinite _
  rw [@Fintype.card_congr _ _ _ hfin
      (unitGraphZModEquivPiOddProdTwoPow (n := m) (m := k) hp hpair).mapEdgeSet]
  convert @card_edgeSet_unitGraph_pi_odd_prod_two_pow r p m k _ (Classical.decRel _) hk using 1
  · rw [Subsingleton.elim hfin _]
  · rw [totient_eq_prod_odd_mul_two_pow hp hpair hk]
    set N : ℕ := ∏ i, p i ^ m i
    set Φ : ℕ := ∏ i, (p i ^ m i).totient
    have hexp : k + (k - 1) = 1 + 2 * (k - 1) := by omega
    have hpow : 2 ^ k * 2 ^ (k - 1) = 2 * 2 ^ (2 * (k - 1)) := by
      rw [← pow_add, hexp, pow_add, pow_one]
    have hmul :
        N * 2 ^ k * (Φ * 2 ^ (k - 1)) = 2 * (N * Φ * 2 ^ (2 * (k - 1))) := by
      calc
        N * 2 ^ k * (Φ * 2 ^ (k - 1)) = (N * Φ) * (2 ^ k * 2 ^ (k - 1)) := by ring
        _ = (N * Φ) * (2 * 2 ^ (2 * (k - 1))) := by rw [hpow]
        _ = 2 * (N * Φ * 2 ^ (2 * (k - 1))) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Conjecture 2.2(2) (code length): if `2 ∈ N_U(ℤ_n)` (`n ≥ 2` even), the edge count of
`unitGraph (ZMod n)` equals `n * φ(n) / 2`. -/
theorem card_edgeSet_unitGraph_zmod_of_not_isUnit_two {n : ℕ} [NeZero n]
    (h2 : ¬ IsUnit (2 : ZMod n)) :
    Fintype.card (unitGraph (ZMod n)).edgeSet = n * n.totient / 2 := by
  have heven : Even n := not_isUnit_two_zmod_iff_even.mp h2
  obtain ⟨r, p, m, k, hk, hp, _, hpair, hneq⟩ :=
    exists_odd_even_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) heven
  subst hneq
  have hpi : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  have hk0 : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  exact @card_edgeSet_unitGraph_zmod_odd_mul_two_pow r p m k hpi hk0 _ hp hpair hk

private lemma finrank_qaryCode_unitGraph_zmod_odd_mul_two_pow (F : Type*) [Field F]
    {r : ℕ} {p m : Fin r → ℕ} {k : ℕ}
    [∀ i, NeZero (p i ^ m i)] [NeZero (2 ^ k)] [NeZero ((∏ i, p i ^ m i) * 2 ^ k)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hm : ∀ i, 1 ≤ m i)
    (hpair : Pairwise fun i j ↦ p i ≠ p j) (hk : 1 ≤ k) :
    Module.finrank F
        ((unitGraph (ZMod ((∏ i, p i ^ m i) * 2 ^ k))).incidenceCode F) =
      (∏ i, p i ^ m i) * 2 ^ k - 1 := by
  classical
  have hfin : Fintype (unitGraph (((i : Fin r) → ZMod (p i ^ m i)) × ZMod (2 ^ k))).edgeSet :=
    Fintype.ofFinite _
  rw [@finrank_incidenceCode_eq_of_iso F _ _ _ _ _
      (unitGraphZModEquivPiOddProdTwoPow (n := m) (m := k) hp hpair) _ _ _ _ _ hfin,
    Subsingleton.elim hfin _,
    @finrank_qaryCode_unitGraph_pi_odd_prod_two_pow F _ r p m k _ (Classical.decRel _) hp hm hk,
    mul_comm]

/-- Conjecture 2.2(2) (dimension): if `2 ∈ N_U(ℤ_n)` (`n ≥ 2` even), for every field `F`
(including `ZMod q` for any odd prime `q`), the primal incidence code generated by the incidence
matrix of `unitGraph (ZMod n)` over `F` has dimension `n - 1`. -/
theorem finrank_qaryCode_unitGraph_zmod_of_not_isUnit_two {F : Type*} [Field F]
    {n : ℕ} [NeZero n] (h2 : ¬ IsUnit (2 : ZMod n)) :
    Module.finrank F
        ((unitGraph (ZMod n)).incidenceCode F) =
      n - 1 := by
  have heven : Even n := not_isUnit_two_zmod_iff_even.mp h2
  obtain ⟨r, p, m, k, hk, hp, hm, hpair, hneq⟩ :=
    exists_odd_even_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) heven
  subst hneq
  have hpi : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  have hk0 : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  exact @finrank_qaryCode_unitGraph_zmod_odd_mul_two_pow F _ r p m k hpi hk0 _ hp hm hpair hk

private lemma hammingMinDist_qaryCode_unitGraph_zmod_odd_mul_two_pow (F : Type*) [Field F]
    [DecidableEq F] {r : ℕ} {p m : Fin r → ℕ} {k : ℕ}
    [∀ i, NeZero (p i ^ m i)] [NeZero (2 ^ k)] [NeZero ((∏ i, p i ^ m i) * 2 ^ k)]
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hm : ∀ i, 1 ≤ m i)
    (hpair : Pairwise fun i j ↦ p i ≠ p j) (hk : 1 ≤ k) :
    Set.hammingMinDist
        (((unitGraph (ZMod ((∏ i, p i ^ m i) * 2 ^ k))).incidenceCode F :
            TauCeti.LinearCode F _) :
          Set ((unitGraph (ZMod ((∏ i, p i ^ m i) * 2 ^ k))).edgeFinset → F)) =
      ((∏ i, p i ^ m i) * 2 ^ k).totient := by
  classical
  have hfin : Fintype (unitGraph (((i : Fin r) → ZMod (p i ^ m i)) × ZMod (2 ^ k))).edgeSet :=
    Fintype.ofFinite _
  rw [@hammingMinDist_incidenceCode_eq_of_iso F _ _ _ _ _ _
      (unitGraphZModEquivPiOddProdTwoPow (n := m) (m := k) hp hpair) _ _ _ _ _ hfin,
    Subsingleton.elim hfin _,
    @hammingMinDist_qaryCode_unitGraph_pi_odd_prod_two_pow F _ _ r p m k _ (Classical.decRel _)
      hp hm hk,
    totient_eq_prod_odd_mul_two_pow hp hpair hk, mul_comm]

/-- Conjecture 2.2(2) (minimum Hamming distance): if `2 ∈ N_U(ℤ_n)` (`n ≥ 2` even), for every
field `F` (including `ZMod q` for any odd prime `q`), the primal incidence code generated by the
incidence matrix of `unitGraph (ZMod n)` over `F` has minimum Hamming distance `φ(n)`. -/
theorem hammingMinDist_qaryCode_unitGraph_zmod_of_not_isUnit_two {F : Type*} [Field F]
    [DecidableEq F] {n : ℕ} [NeZero n] (h2 : ¬ IsUnit (2 : ZMod n)) :
    Set.hammingMinDist
        (((unitGraph (ZMod n)).incidenceCode F :
            TauCeti.LinearCode F _) :
          Set ((unitGraph (ZMod n)).edgeFinset → F)) =
      n.totient := by
  have heven : Even n := not_isUnit_two_zmod_iff_even.mp h2
  obtain ⟨r, p, m, k, hk, hp, hm, hpair, hneq⟩ :=
    exists_odd_even_prime_pow_factorization (Nat.one_le_of_lt (NeZero.pos n)) heven
  subst hneq
  have hpi : ∀ i, NeZero (p i ^ m i) := fun i ↦ ⟨pow_ne_zero (m i) (hp i).1.ne_zero⟩
  have hk0 : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  exact @hammingMinDist_qaryCode_unitGraph_zmod_odd_mul_two_pow F _ _ r p m k hpi hk0 _ hp hm
    hpair hk

end ConjectureTwo

end

end Papers.arxiv_2503_03421
