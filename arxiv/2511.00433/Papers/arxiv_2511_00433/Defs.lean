module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Automorphic Subgroups of Finite Groups", arXiv:2511.00433,
   https://arxiv.org/abs/2511.00433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.BirkhoffSublattice
public import PaperLib.Order.Lattice.DivisorLattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Order.Sublattice
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Core Definitions and Poset Carrier for Automorphic Subgroup Classes

Defines $H \equiv K$ (`AutRel`), $\mathrm{AutCl}(G) = L(G)/{\equiv}$ (`AutCl`), its partial order
$\lesssim$ (`AutCl.instPartialOrder`), upper-triangular $2 \times 2$ matrices
(`AffineUpperTriangular`), the quaternion model sublattice (`QuatAutClSublattice`), and the
$5$-element Heisenberg conjecture poset (`HeisFig9Poset`).
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

/-! ### 1. Automorphic Equivalence and Quotient Poset $\mathrm{AutCl}(G)$ -/

section AutClCarrier

variable {G : Type*} [Group G]

/-- Two subgroups $H, K \le G$ are *automorphic* ($H \equiv K$) if there exists a group
automorphism $f \in \mathrm{Aut}(G)$ such that $f(H) = K$. -/
def AutRel (H K : Subgroup G) : Prop :=
  ∃ f : MulAut G, H.map f.toMonoidHom = K

/-- Definitional unfolding of `AutRel`. -/
theorem autRel_def (H K : Subgroup G) :
    AutRel H K = ∃ f : MulAut G, H.map f.toMonoidHom = K :=
  rfl

/-- Reflexivity of `AutRel`. -/
theorem autRel_refl (H : Subgroup G) : AutRel H H :=
  ⟨1, Subgroup.map_id H⟩

/-- Symmetry of `AutRel`. -/
theorem autRel_symm {H K : Subgroup G} (h : AutRel H K) : AutRel K H := by
  rcases h with ⟨f, rfl⟩
  refine ⟨f⁻¹, ?_⟩
  rw [Subgroup.map_map]
  have hcomp : f⁻¹.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G := by
    ext x; simp
  rw [hcomp, Subgroup.map_id]

/-- Transitivity of `AutRel`. -/
theorem autRel_trans {H K L : Subgroup G} (h₁ : AutRel H K) (h₂ : AutRel K L) :
    AutRel H L := by
  rcases h₁ with ⟨f₁, rfl⟩
  rcases h₂ with ⟨f₂, rfl⟩
  exact ⟨f₂ * f₁, by rw [Subgroup.map_map]; rfl⟩

end AutClCarrier

/-- The setoid on `Subgroup G` induced by the action of `MulAut G`. -/
def autSetoid (G : Type*) [Group G] : Setoid (Subgroup G) where
  r := AutRel
  iseqv := ⟨autRel_refl, autRel_symm, autRel_trans⟩

/-- The set $\mathrm{AutCl}(G) = L(G) / {\equiv}$ of classes of automorphic subgroups of $G$. -/
def AutCl (G : Type*) [Group G] : Type _ :=
  Quotient (autSetoid G)

section AutClOps

variable {G : Type*} [Group G]

/-- The canonical projection $H \mapsto [H]$ from `Subgroup G` to `AutCl G`. -/
def AutCl.mk (H : Subgroup G) : AutCl G :=
  Quotient.mk (autSetoid G) H

/-- Equality of classes in `AutCl G` is automorphic equivalence of representatives. -/
@[simp, grind =]
theorem AutCl.mk_eq_mk_iff {H K : Subgroup G} :
    AutCl.mk H = AutCl.mk K ↔ AutRel H K :=
  Quotient.eq''

/-- Cardinality of a subgroup is an invariant of its automorphic class. -/
noncomputable def AutCl.natCard : AutCl G → ℕ :=
  Quotient.lift (fun H : Subgroup G ↦ Nat.card H) fun _ _ ⟨f, hf⟩ ↦ by
    subst hf
    exact Nat.card_congr (f.subgroupMap _).toEquiv

/-- Evaluating `AutCl.natCard` on a class representative `[H]`. -/
@[simp, grind =]
theorem AutCl.natCard_mk (H : Subgroup G) : AutCl.natCard (AutCl.mk H) = Nat.card H :=
  rfl

/-- Auxiliary ordering predicate on representatives of `AutCl G`. -/
def autLeAux (H K : Subgroup G) : Prop :=
  ∃ f : MulAut G, H.map f.toMonoidHom ≤ K

lemma autLeAux_congr {H₁ H₂ K₁ K₂ : Subgroup G}
    (hH : AutRel H₁ H₂) (hK : AutRel K₁ K₂) :
    autLeAux H₁ K₁ = autLeAux H₂ K₂ := by
  apply propext
  constructor
  · rintro ⟨f, hf⟩
    rcases autRel_symm hH with ⟨φ₁, hφ₁⟩
    rcases hK with ⟨φ₂, hφ₂⟩
    refine ⟨φ₂ * f * φ₁, ?_⟩
    calc
      H₂.map (φ₂ * f * φ₁).toMonoidHom
          = ((H₂.map φ₁.toMonoidHom).map f.toMonoidHom).map φ₂.toMonoidHom := by
            rw [Subgroup.map_map, Subgroup.map_map]; rfl
      _ ≤ K₁.map φ₂.toMonoidHom := by rw [hφ₁]; exact Subgroup.map_mono hf
      _ = K₂ := hφ₂
  · rintro ⟨f, hf⟩
    rcases hH with ⟨φ₁, hφ₁⟩
    rcases autRel_symm hK with ⟨φ₂, hφ₂⟩
    refine ⟨φ₂ * f * φ₁, ?_⟩
    calc
      H₁.map (φ₂ * f * φ₁).toMonoidHom
          = ((H₁.map φ₁.toMonoidHom).map f.toMonoidHom).map φ₂.toMonoidHom := by
            rw [Subgroup.map_map, Subgroup.map_map]; rfl
      _ ≤ K₂.map φ₂.toMonoidHom := by rw [hφ₁]; exact Subgroup.map_mono hf
      _ = K₁ := hφ₂

/-- The ordering relation $[H] \lesssim [K]$ on `AutCl G`, defined by existence of
$f \in \mathrm{Aut}(G)$ with $f(H) \le K$. -/
def AutCl.le : AutCl G → AutCl G → Prop :=
  Quotient.lift₂ autLeAux fun _ _ _ _ h₁ h₂ ↦ autLeAux_congr h₁ h₂

/-- Partial order structure on $\mathrm{AutCl}(G)$ for any finite group $G$ (Lemma 2.1). -/
instance AutCl.instPartialOrder [Finite G] : PartialOrder (AutCl G) where
  le := AutCl.le
  le_refl x := Quotient.inductionOn x fun H ↦
    ⟨1, by change H.map (MonoidHom.id G) ≤ H; rw [Subgroup.map_id]⟩
  le_trans x y z := Quotient.inductionOn₃ x y z fun H₁ H₂ H₃ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦
    ⟨f₂ * f₁, by
      calc
        H₁.map (f₂ * f₁).toMonoidHom = (H₁.map f₁.toMonoidHom).map f₂.toMonoidHom := by
          rw [Subgroup.map_map]; rfl
        _ ≤ H₂.map f₂.toMonoidHom := Subgroup.map_mono hf₁
        _ ≤ H₃ := hf₂⟩
  le_antisymm x y := Quotient.inductionOn₂ x y fun H₁ H₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ by
    apply Quotient.sound
    refine ⟨f₁, Subgroup.eq_of_le_of_card_ge hf₁ ?_⟩
    calc Nat.card H₂ = Nat.card (H₂.map f₂.toMonoidHom) :=
          Nat.card_congr (f₂.subgroupMap H₂).toEquiv
      _ ≤ Nat.card H₁ := Subgroup.card_le_of_le hf₂
      _ = Nat.card (H₁.map f₁.toMonoidHom) :=
          Nat.card_congr (f₁.subgroupMap H₁).toEquiv

/-- Unfolding of `≤` on `AutCl G` on class representatives. -/
@[simp, grind =]
theorem AutCl.mk_le_mk_iff [Finite G] {H K : Subgroup G} :
    AutCl.mk H ≤ AutCl.mk K ↔ ∃ f : MulAut G, H.map f.toMonoidHom ≤ K :=
  Iff.rfl

/-- The bottom element `[⊥]` of `AutCl G` for finite $G$. -/
instance AutCl.instOrderBot [Finite G] : OrderBot (AutCl G) where
  bot := AutCl.mk ⊥
  bot_le x := Quotient.inductionOn x fun H ↦
    ⟨1, by change (⊥ : Subgroup G).map (MonoidHom.id G) ≤ H; rw [Subgroup.map_id]; exact bot_le⟩

/-- The top element `[⊤]` of `AutCl G` for finite $G$. -/
instance AutCl.instOrderTop [Finite G] : OrderTop (AutCl G) where
  top := AutCl.mk ⊤
  le_top x := Quotient.inductionOn x fun H ↦
    ⟨1, by change H.map (MonoidHom.id G) ≤ ⊤; rw [Subgroup.map_id]; exact le_top⟩

/-- Bounded order instance on `AutCl G` for finite $G$. -/
instance AutCl.instBoundedOrder [Finite G] : BoundedOrder (AutCl G) where

/-- `AutCl G` is finite whenever `G` is finite. -/
noncomputable instance AutCl.instFintype [Fintype G] : Fintype (AutCl G) := by
  classical
  exact Quotient.fintype (autSetoid G)

end AutClOps

end Papers.arxiv_2511_00433

end

/-! ### 2. Shared Matrix, Quaternion, and Heisenberg Carriers -/

public section

namespace Papers.arxiv_2511_00433

private def upperTriMat (R : Type*) [Ring R] (b a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1

private lemma upperTriMat_mul (R : Type*) [Ring R] (b₁ a₁ b₂ a₂ : R) :
    upperTriMat R b₁ a₁ * upperTriMat R b₂ a₂ =
      upperTriMat R (b₁ + a₁ * b₂) (a₁ * a₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma upperTriMat_zero_one (R : Type*) [Ring R] :
    upperTriMat R (0 : R) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def affineToMatrixUnits (R : Type*) [Ring R] :
    TauCeti.AffineGroup R →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun g :=
    { val := upperTriMat R g.left.toAdd (g.right : R)
      inv := upperTriMat R (-((g.right⁻¹ : Rˣ) : R) * g.left.toAdd) ((g.right⁻¹ : Rˣ) : R)
      val_inv := by
        rw [upperTriMat_mul, Units.mul_inv]
        have h :
            g.left.toAdd + (g.right : R) * (-((g.right⁻¹ : Rˣ) : R) * g.left.toAdd) = 0 := by
          rw [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
        rw [h, upperTriMat_zero_one]
      inv_val := by
        rw [upperTriMat_mul, Units.inv_mul]
        have h : -((g.right⁻¹ : Rˣ) : R) * g.left.toAdd +
            ((g.right⁻¹ : Rˣ) : R) * g.left.toAdd = 0 := by
          rw [neg_mul, neg_add_cancel]
        rw [h, upperTriMat_zero_one] }
  map_one' := Units.ext (upperTriMat_zero_one R)
  map_mul' g₁ g₂ := Units.ext <| by
    change upperTriMat R (g₁ * g₂).left.toAdd ((g₁ * g₂).right : R) =
      upperTriMat R g₁.left.toAdd (g₁.right : R) *
        upperTriMat R g₂.left.toAdd (g₂.right : R)
    rw [upperTriMat_mul]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      TauCeti.affineAction_apply_toAdd, Units.val_mul]

private theorem affineToMatrixUnits_injective (R : Type*) [Ring R] :
    Function.Injective (affineToMatrixUnits R) := fun g₁ g₂ h ↦ by
  have hmat := congrArg Units.val h
  exact SemidirectProduct.ext
    (Multiplicative.toAdd.injective (congr_fun₂ hmat 0 1)) (Units.ext (congr_fun₂ hmat 0 0))

private theorem mem_range_affineToMatrixUnits_iff {R : Type*} [Ring R]
    (M : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    M ∈ (affineToMatrixUnits R).range ↔
      (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨rfl, rfl⟩, fun ⟨h10, h11⟩ ↦ ?_⟩
  have he : ((M⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
    have hmul := congr_fun₂ (Units.mul_inv M) 1 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, h11,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] using hmul
  have hac : (M : Matrix (Fin 2) (Fin 2) R) 0 0 *
      ((M⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
    have hmul := congr_fun₂ (Units.mul_inv M) 0 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, he] using hmul
  have hca : ((M⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 0 0 *
      (M : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
    have hmul := congr_fun₂ (Units.inv_mul M) 0 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using hmul
  let u : Rˣ := ⟨(M : Matrix (Fin 2) (Fin 2) R) 0 0,
    ((M⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 0 0, hac, hca⟩
  refine ⟨⟨Multiplicative.ofAdd ((M : Matrix (Fin 2) (Fin 2) R) 0 1), u⟩, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact h10.symm
  · exact h11.symm

/-- The subgroup of $2 \times 2$ upper-triangular invertible matrices over $\mathbb{Z}/n\mathbb{Z}$
of the form $\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}$ with
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$ and $b \in \mathbb{Z}/n\mathbb{Z}$. -/
def AffineUpperTriangular (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :=
  (affineToMatrixUnits (ZMod n)).range

/-- Membership in `AffineUpperTriangular n` characterizes matrices with bottom row $(0, 1)$. -/
@[simp]
theorem mem_affineUpperTriangular_iff (n : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :
    M ∈ AffineUpperTriangular n ↔
      (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 0 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) (ZMod n)) 1 1 = 1 :=
  mem_range_affineToMatrixUnits_iff M

/-- Isomorphism between `TauCeti.AffineGroup (ZMod n)` and `AffineUpperTriangular n`. -/
noncomputable def affineMulEquivUpperTriangular (n : ℕ) :
    TauCeti.AffineGroup (ZMod n) ≃* AffineUpperTriangular n :=
  MonoidHom.ofInjective (affineToMatrixUnits_injective (ZMod n))

end Papers.arxiv_2511_00433

end

@[expose] public section

namespace Papers.arxiv_2511_00433

open PaperLib

/-- The sublattice of $T(2m) \times \mathrm{Bool}$ consisting of pairs $(c, b)$ where $c \mid 2m$
and $b = \mathrm{true} \implies 2 \mid c$. -/
@[ext]
structure QuatAutClSublattice (m : ℕ) where
  /-- The divisor parameter $c \in T(2m)$. -/
  div : Order.DivisorLattice (2 * m)
  /-- Whether the class consists of dicyclic subgroups (`true`) or cyclic subgroups (`false`). -/
  isDicyclic : Bool
  /-- Every dicyclic class has even divisor parameter $c = 2d$. -/
  even_of_isDicyclic : isDicyclic = true → Even div.1

/-- The $5$-element poset with bottom $0$, two incomparable atoms $1$ and $2$, join $3$, and
top $4$, representing the Hasse diagram of Figure 9 for
$\mathrm{AutCl}(\mathrm{Heis}(\mathbb{Z}_p))$
($p$ odd prime). -/
@[ext]
structure HeisFig9Poset where
  /-- Underlying vertex label in `Fin 5`. -/
  val : Fin 5
deriving DecidableEq, Fintype

end Papers.arxiv_2511_00433

end
