module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16178.GeneratorBounds
public import Papers.arxiv_2510_16178.PolycyclicNu

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Eight-Generator Presentation of $\nu(G)$ and Four-Generator Presentation of $G \otimes G$

This module formalizes the two presentations in Section 4 of `arXiv:2510.16178` in Lean with
standard axioms:
- Theorem A / Theorem 4.5: the 8-generator presentation
  $M = \langle x_1, y_1, x_2, y_2, u, v, w, z \mid \dots \rangle$ of $\nu(G)$ for a finite
  metacyclic group $G = g(a, b; m, n, r, s)$ with $m$ odd, and its canonical epimorphism
  $\psi : M \twoheadrightarrow \nu(G)$.
- Corollary 4.6: the 4-generator abelian presentation
  $A = \langle u, v, w, z \mid \dots \rangle$ of $G \otimes G \cong \Upsilon(G)$, and its
  canonical epimorphism $\psi_A : A \twoheadrightarrow \Upsilon(G)$.

The two-sided inverse isomorphisms $M \simeq_* \nu(G)$ and $A \simeq_* G \otimes G$ are
completed in `Papers.arxiv_2510_16178.TheoremAProof` via the effective iterated semidirect
product $K = (A \rtimes_f G) \rtimes_\varepsilon G^\varphi$ of Theorem 4.7.

## Main declarations

- `Papers.arxiv_2510_16178.metacyclicThmARel`,
  `Papers.arxiv_2510_16178.metacyclicThmARelSet`,
  `Papers.arxiv_2510_16178.MetacyclicThmAGroup`: the 8-generator presented group $M$ of
  Theorem A / Theorem 4.5 ( / ).
- `Papers.arxiv_2510_16178.metacyclicThmAToNu`,
  `Papers.arxiv_2510_16178.metacyclicThmAToNu_surjective`: the canonical epimorphism
  $\psi : M \twoheadrightarrow \nu(G)$.
- `Papers.arxiv_2510_16178.metacyclicTensorRel`,
  `Papers.arxiv_2510_16178.metacyclicTensorRelSet`,
  `Papers.arxiv_2510_16178.MetacyclicTensorGroup`: the 4-generator abelian presented group $A$
  of Corollary 4.6.
- `Papers.arxiv_2510_16178.metacyclicTensorToUpsilon`,
  `Papers.arxiv_2510_16178.metacyclicTensorToUpsilon_surjective`: the canonical epimorphism
  $\psi_A : A \twoheadrightarrow \Upsilon(G)$.

## Source correspondence

- Theorem A / Theorem 4.5 (, , Section 4, lines 431–447):
  `metacyclicThmARel`, `metacyclicThmARelSet`, `MetacyclicThmAGroup`, `metacyclicThmAToNu`,
  `metacyclicThmAToNu_surjective`.
- Corollary 4.6 (, Section 4, lines 450–455): `metacyclicTensorRel`,
  `metacyclicTensorRelSet`, `MetacyclicTensorGroup`, `metacyclicTensorToUpsilon`,
  `metacyclicTensorToUpsilon_surjective`.

-/

public section

namespace Papers.arxiv_2510_16178

private lemma rcomm_eq_one_iff {H : Type*} [Group H] {a b : H} :
    rcomm a b = 1 ↔ Commute a b := by
  rw [rcomm_def, commute_iff_eq]
  constructor
  · intro h
    calc a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
      _ = b * a := by rw [h, mul_one]
  · intro h
    calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (a * b) := by group
      _ = a⁻¹ * b⁻¹ * (b * a) := by rw [h]
      _ = 1 := by group

private lemma zpow_eq_one_iff_pow_natAbs_eq_one {H : Type*} [Group H] (x : H) (k : ℤ) :
    x ^ k = 1 ↔ x ^ k.natAbs = 1 := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, inv_eq_one]
    rfl

/-! ### 1. Eight-Generator Presentation $M$ of $\nu(G)$ (`TEO.A` / `thm: 1`) -/

/-- Indexed list of the 46 defining relators on 8 generators
$0 \mapsto x_1, 1 \mapsto y_1, 2 \mapsto x_2, 3 \mapsto y_2,
 4 \mapsto u, 5 \mapsto v, 6 \mapsto w, 7 \mapsto z$
for the 8-generator presentation of $\nu(G)$ on $G = g(a, b; m, n, r, s)$. -/
@[expose] def metacyclicThmARel (m n r s : ℕ) : Fin 46 → FreeGroup (Fin 8) :=
  let x₁ : FreeGroup (Fin 8) := FreeGroup.of 0
  let y₁ : FreeGroup (Fin 8) := FreeGroup.of 1
  let x₂ : FreeGroup (Fin 8) := FreeGroup.of 2
  let y₂ : FreeGroup (Fin 8) := FreeGroup.of 3
  let u : FreeGroup (Fin 8) := FreeGroup.of 4
  let v : FreeGroup (Fin 8) := FreeGroup.of 5
  let w : FreeGroup (Fin 8) := FreeGroup.of 6
  let z : FreeGroup (Fin 8) := FreeGroup.of 7
  let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
  let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
  let ob := metacyclicOrderB m n s
  let k := metacyclicK m n r s
  let expU := Nat.gcd m (Nat.gcd (emFunc m r ob).natAbs (s * k))
  let expZ := Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (s * k) (emFunc m r ob').natAbs))
  ![x₁ ^ m,
    x₂ ^ m,
    y₁ ^ n * (x₁ ^ s)⁻¹,
    y₂ ^ n * (x₂ ^ s)⁻¹,
    rcomm x₁ y₁ * (x₁ ^ ((r : ℤ) - 1))⁻¹,
    rcomm x₂ y₂ * (x₂ ^ ((r : ℤ) - 1))⁻¹,
    rcomm x₁ y₂ * u⁻¹,
    rcomm x₁ x₂ * v⁻¹,
    rcomm y₁ y₂ * w⁻¹,
    rcomm y₁ x₂ * (u⁻¹ * z)⁻¹,
    v ^ oa',
    w ^ (n * Nat.gcd k ((r : ℤ) - 1).natAbs),
    u ^ s * (w ^ n)⁻¹,
    (u⁻¹ * z) ^ s * (w ^ n)⁻¹,
    v ^ s * (u ^ emFunc m r n)⁻¹,
    (u⁻¹ * z) ^ emFunc m r n * (u ^ emFunc m r n)⁻¹,
    u ^ expU,
    z ^ expZ,
    rconj u x₁ * u⁻¹,
    rconj u x₂ * u⁻¹,
    rconj u y₁ * (u ^ r)⁻¹,
    rconj u y₂ * (u ^ r)⁻¹,
    rcomm v x₁, rcomm v y₁, rcomm v x₂, rcomm v y₂,
    rcomm v u, rcomm v v, rcomm v w, rcomm v z,
    rcomm w x₁, rcomm w y₁, rcomm w x₂, rcomm w y₂,
    rcomm w u, rcomm w v, rcomm w w, rcomm w z,
    rcomm z x₁, rcomm z y₁, rcomm z x₂, rcomm z y₂,
    rcomm z u, rcomm z v, rcomm z w, rcomm z z]

/-- Relator set `Set.range (metacyclicThmARel m n r s)` for the 8-generator presentation of
$\nu(G)$ on $G = g(a, b; m, n, r, s)$. -/
def metacyclicThmARelSet (m n r s : ℕ) : Set (FreeGroup (Fin 8)) :=
  Set.range (metacyclicThmARel m n r s)

/-- The 8-generator presented group $M = \langle x_1, y_1, x_2, y_2, u, v, w, z \mid \dots \rangle$
for $\nu(G)$ on $G = g(a, b; m, n, r, s)$. -/
def MetacyclicThmAGroup (m n r s : ℕ) : Type :=
  PresentedGroup (metacyclicThmARelSet m n r s)
deriving Group, Inhabited

namespace MetacyclicThmAGroup

/-- Generator $x_1$ (corresponding to $a$) of `MetacyclicThmAGroup m n r s`. -/
def x₁ {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (0 : Fin 8)

/-- Generator $y_1$ (corresponding to $b$) of `MetacyclicThmAGroup m n r s`. -/
def y₁ {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (1 : Fin 8)

/-- Generator $x_2$ (corresponding to $a^\varphi$) of `MetacyclicThmAGroup m n r s`. -/
def x₂ {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (2 : Fin 8)

/-- Generator $y_2$ (corresponding to $b^\varphi$) of `MetacyclicThmAGroup m n r s`. -/
def y₂ {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (3 : Fin 8)

/-- Generator $u$ (corresponding to $[a, b^\varphi]$) of `MetacyclicThmAGroup m n r s`. -/
def u {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (4 : Fin 8)

/-- Generator $v$ (corresponding to $[a, a^\varphi]$) of `MetacyclicThmAGroup m n r s`. -/
def v {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (5 : Fin 8)

/-- Generator $w$ (corresponding to $[b, b^\varphi]$) of `MetacyclicThmAGroup m n r s`. -/
def w {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (6 : Fin 8)

/-- Generator $z$ (corresponding to $[a, b^\varphi][b, a^\varphi]$) of
`MetacyclicThmAGroup m n r s`. -/
def z {m n r s : ℕ} : MetacyclicThmAGroup m n r s := PresentedGroup.of (7 : Fin 8)

/-- Universal property of `MetacyclicThmAGroup m n r s` on the 8 generators
$(x_1, y_1, x_2, y_2, u, v, w, z)$. -/
def lift {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H)
    (hrels : ∀ i : Fin 46,
      FreeGroup.lift ![vx₁, vy₁, vx₂, vy₂, vu, vv, vw, vz] (metacyclicThmARel m n r s i) = 1) :
    MetacyclicThmAGroup m n r s →* H :=
  PresentedGroup.toGroup (f := ![vx₁, vy₁, vx₂, vy₂, vu, vv, vw, vz]) <| by
    rintro _ ⟨i, rfl⟩
    exact hrels i

@[simp] theorem lift_x₁ {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels x₁ = vx₁ :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_y₁ {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels y₁ = vy₁ :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_x₂ {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels x₂ = vx₂ :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_y₂ {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels y₂ = vy₂ :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_u {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels u = vu :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_v {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels v = vv :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_w {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels w = vw :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_z {m n r s : ℕ} {H : Type*} [Group H]
    (vx₁ vy₁ vx₂ vy₂ vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vx₁ vy₁ vx₂ vy₂ vu vv vw vz hrels z = vz :=
  PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `MetacyclicThmAGroup m n r s` on the 8 generators. -/
@[ext]
theorem hom_ext {m n r s : ℕ} {H : Type*} [Group H]
    {f g : MetacyclicThmAGroup m n r s →* H}
    (hx₁ : f x₁ = g x₁) (hy₁ : f y₁ = g y₁) (hx₂ : f x₂ = g x₂) (hy₂ : f y₂ = g y₂)
    (hu : f u = g u) (hv : f v = g v) (hw : f w = g w) (hz : f z = g z) :
    f = g := by
  refine PresentedGroup.ext fun i ↦ ?_
  fin_cases i <;> assumption

private lemma mk_rel_eq_one {m n r s : ℕ} (i : Fin 46) :
    (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s i) :
      MetacyclicThmAGroup m n r s) = 1 :=
  PresentedGroup.one_of_mem ⟨i, rfl⟩

/-- Defining relation $x_1^m = 1$ in `MetacyclicThmAGroup`. -/
theorem x₁_pow_m {m n r s : ℕ} : (x₁ : MetacyclicThmAGroup m n r s) ^ m = 1 := by
  have h : (x₁ : MetacyclicThmAGroup m n r s) ^ m =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 0) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel_eq_one 0)

/-- Defining relation $x_2^m = 1$ in `MetacyclicThmAGroup`. -/
theorem x₂_pow_m {m n r s : ℕ} : (x₂ : MetacyclicThmAGroup m n r s) ^ m = 1 := by
  have h : (x₂ : MetacyclicThmAGroup m n r s) ^ m =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 1) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel_eq_one 1)

/-- Defining relation $y_1^n = x_1^s$ in `MetacyclicThmAGroup`. -/
theorem y₁_pow_n {m n r s : ℕ} :
    (y₁ : MetacyclicThmAGroup m n r s) ^ n = x₁ ^ s := by
  have h : (y₁ : MetacyclicThmAGroup m n r s) ^ n * (x₁ ^ s)⁻¹ =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 2) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_mul, map_inv, map_pow]; rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 2))

/-- Defining relation $y_2^n = x_2^s$ in `MetacyclicThmAGroup`. -/
theorem y₂_pow_n {m n r s : ℕ} :
    (y₂ : MetacyclicThmAGroup m n r s) ^ n = x₂ ^ s := by
  have h : (y₂ : MetacyclicThmAGroup m n r s) ^ n * (x₂ ^ s)⁻¹ =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 3) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_mul, map_inv, map_pow]; rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 3))

/-- Defining relation $[x_1, y_1] = x_1^{r - 1}$ in `MetacyclicThmAGroup`. -/
theorem rcomm_x₁_y₁ {m n r s : ℕ} :
    rcomm (x₁ : MetacyclicThmAGroup m n r s) y₁ = x₁ ^ ((r : ℤ) - 1) := by
  have h : rcomm (x₁ : MetacyclicThmAGroup m n r s) y₁ * (x₁ ^ ((r : ℤ) - 1))⁻¹ =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 4) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]
    simp only [Matrix.cons_val, map_mul, map_inv, map_zpow, map_rcomm]
    rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 4))

/-- Defining relation $y_1^{-1} x_1 y_1 = x_1^r$ in `MetacyclicThmAGroup`. -/
theorem conj_x₁_y₁ {m n r s : ℕ} :
    (y₁ : MetacyclicThmAGroup m n r s)⁻¹ * x₁ * y₁ = x₁ ^ r := by
  have h := rcomm_x₁_y₁ (m := m) (n := n) (r := r) (s := s)
  rw [rcomm_def, zpow_sub_one, zpow_natCast] at h
  calc (y₁ : MetacyclicThmAGroup m n r s)⁻¹ * x₁ * y₁
      = x₁ * (x₁⁻¹ * y₁⁻¹ * x₁ * y₁) := by group
    _ = x₁ * (x₁ ^ r * x₁⁻¹) := by rw [h]
    _ = x₁ ^ r := by rw [← mul_assoc, ← pow_succ', pow_succ, mul_inv_cancel_right]

/-- Defining relation $[x_2, y_2] = x_2^{r - 1}$ in `MetacyclicThmAGroup`. -/
theorem rcomm_x₂_y₂ {m n r s : ℕ} :
    rcomm (x₂ : MetacyclicThmAGroup m n r s) y₂ = x₂ ^ ((r : ℤ) - 1) := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 5
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_zpow, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $y_2^{-1} x_2 y_2 = x_2^r$ in `MetacyclicThmAGroup`. -/
theorem conj_x₂_y₂ {m n r s : ℕ} :
    (y₂ : MetacyclicThmAGroup m n r s)⁻¹ * x₂ * y₂ = x₂ ^ r := by
  have h := rcomm_x₂_y₂ (m := m) (n := n) (r := r) (s := s)
  rw [rcomm_def, zpow_sub_one, zpow_natCast] at h
  calc (y₂ : MetacyclicThmAGroup m n r s)⁻¹ * x₂ * y₂
      = x₂ * (x₂⁻¹ * y₂⁻¹ * x₂ * y₂) := by group
    _ = x₂ * (x₂ ^ r * x₂⁻¹) := by rw [h]
    _ = x₂ ^ r := by rw [← mul_assoc, ← pow_succ', pow_succ, mul_inv_cancel_right]

/-- Defining relation $[x_1, y_2] = u$ in `MetacyclicThmAGroup`. -/
theorem rcomm_x₁_y₂ {m n r s : ℕ} :
    rcomm (x₁ : MetacyclicThmAGroup m n r s) y₂ = u := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 6
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $[x_1, x_2] = v$ in `MetacyclicThmAGroup`. -/
theorem rcomm_x₁_x₂ {m n r s : ℕ} :
    rcomm (x₁ : MetacyclicThmAGroup m n r s) x₂ = v := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 7
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $[y_1, y_2] = w$ in `MetacyclicThmAGroup`. -/
theorem rcomm_y₁_y₂ {m n r s : ℕ} :
    rcomm (y₁ : MetacyclicThmAGroup m n r s) y₂ = w := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 8
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $[y_1, x_2] = u^{-1} z$ in `MetacyclicThmAGroup`. -/
theorem rcomm_y₁_x₂ {m n r s : ℕ} :
    rcomm (y₁ : MetacyclicThmAGroup m n r s) x₂ = u⁻¹ * z := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 9
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $v^{\gcd(m, |r - 1|)} = 1$ in `MetacyclicThmAGroup`. -/
theorem v_pow_gcd {m n r s : ℕ} :
    (v : MetacyclicThmAGroup m n r s) ^ Nat.gcd m ((r : ℤ) - 1).natAbs = 1 := by
  have h : (v : MetacyclicThmAGroup m n r s) ^ Nat.gcd m ((r : ℤ) - 1).natAbs =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 10) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel_eq_one 10)

/-- Defining relation $w^{n \gcd(k, |r - 1|)} = 1$ in `MetacyclicThmAGroup`. -/
theorem w_pow_mul_gcd {m n r s : ℕ} :
    (w : MetacyclicThmAGroup m n r s) ^
      (n * Nat.gcd (metacyclicK m n r s) ((r : ℤ) - 1).natAbs) = 1 := by
  have h : (w : MetacyclicThmAGroup m n r s) ^
      (n * Nat.gcd (metacyclicK m n r s) ((r : ℤ) - 1).natAbs) =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 11) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel_eq_one 11)

/-- Defining relation $u^s = w^n$ in `MetacyclicThmAGroup`. -/
theorem u_pow_s_eq_w_pow_n {m n r s : ℕ} :
    (u : MetacyclicThmAGroup m n r s) ^ s = w ^ n := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 12
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $(u^{-1} z)^s = w^n$ in `MetacyclicThmAGroup`. -/
theorem u_inv_mul_z_pow_s_eq_w_pow_n {m n r s : ℕ} :
    ((u : MetacyclicThmAGroup m n r s)⁻¹ * z) ^ s = w ^ n := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 13
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $v^s = u^{E_m(r, n)}$ in `MetacyclicThmAGroup`. -/
theorem v_pow_s_eq_u_zpow_emFunc {m n r s : ℕ} :
    (v : MetacyclicThmAGroup m n r s) ^ s = u ^ emFunc m r n := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 14
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow, map_zpow] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $(u^{-1} z)^{E_m(r, n)} = u^{E_m(r, n)}$ in `MetacyclicThmAGroup`. -/
theorem u_inv_mul_z_zpow_emFunc_eq {m n r s : ℕ} :
    ((u : MetacyclicThmAGroup m n r s)⁻¹ * z) ^ emFunc m r n = u ^ emFunc m r n := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 15
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_zpow] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $u^{\gcd(m, |E_m(r, o(b))|, s k)} = 1$ in `MetacyclicThmAGroup`. -/
theorem u_pow_gcd {m n r s : ℕ} :
    (u : MetacyclicThmAGroup m n r s) ^
      Nat.gcd m (Nat.gcd (emFunc m r (metacyclicOrderB m n s)).natAbs
        (s * metacyclicK m n r s)) = 1 := by
  have h : (u : MetacyclicThmAGroup m n r s) ^
      Nat.gcd m (Nat.gcd (emFunc m r (metacyclicOrderB m n s)).natAbs
        (s * metacyclicK m n r s)) =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 16) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel_eq_one 16)

/-- Defining relation $z^{\gcd(o'(a), o'(b), s k, |E_m(r, o'(b))|)} = 1$ in
`MetacyclicThmAGroup`. -/
theorem z_pow_gcd {m n r s : ℕ} :
    let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
    let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
    (z : MetacyclicThmAGroup m n r s) ^
      Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (s * metacyclicK m n r s)
        (emFunc m r ob').natAbs)) = 1 := by
  have h : (let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
      let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
      (z : MetacyclicThmAGroup m n r s) ^
        Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (s * metacyclicK m n r s)
          (emFunc m r ob').natAbs))) =
      (PresentedGroup.mk (metacyclicThmARelSet m n r s) (metacyclicThmARel m n r s 17) :
        MetacyclicThmAGroup m n r s) := by
    dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel_eq_one 17)

/-- Defining relation $u^{x_1} = u$ in `MetacyclicThmAGroup`. -/
theorem rconj_u_x₁ {m n r s : ℕ} :
    rconj (u : MetacyclicThmAGroup m n r s) x₁ = u := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 18
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rconj] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $u^{x_2} = u$ in `MetacyclicThmAGroup`. -/
theorem rconj_u_x₂ {m n r s : ℕ} :
    rconj (u : MetacyclicThmAGroup m n r s) x₂ = u := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 19
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rconj] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $u^{y_1} = u^r$ in `MetacyclicThmAGroup`. -/
theorem rconj_u_y₁ {m n r s : ℕ} :
    rconj (u : MetacyclicThmAGroup m n r s) y₁ = u ^ r := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 20
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow, map_rconj] at h
  exact eq_of_mul_inv_eq_one h

/-- Defining relation $u^{y_2} = u^r$ in `MetacyclicThmAGroup`. -/
theorem rconj_u_y₂ {m n r s : ℕ} :
    rconj (u : MetacyclicThmAGroup m n r s) y₂ = u ^ r := by
  have h := mk_rel_eq_one (m := m) (n := n) (r := r) (s := s) 21
  dsimp only [metacyclicThmARel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow, map_rconj] at h
  exact eq_of_mul_inv_eq_one h

/-- Centrality of $v$, $w$, and $z$ in `MetacyclicThmAGroup m n r s`. -/
theorem commute_vwz {m n r s : ℕ} (g : MetacyclicThmAGroup m n r s) :
    Commute v g ∧ Commute w g ∧ Commute z g := by
  have hgen : ∀ (c : MetacyclicThmAGroup m n r s),
      rcomm c x₁ = 1 → rcomm c y₁ = 1 → rcomm c x₂ = 1 → rcomm c y₂ = 1 →
      rcomm c u = 1 → rcomm c v = 1 → rcomm c w = 1 → rcomm c z = 1 →
      ∀ h : MetacyclicThmAGroup m n r s, Commute c h := by
    intro c hx₁ hy₁ hx₂ hy₂ hu hv hw hz h
    refine PresentedGroup.induction_on (C := fun h : MetacyclicThmAGroup m n r s ↦ Commute c h)
      h ?_
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact Commute.one_right c
    | of i =>
      fin_cases i
      · exact rcomm_eq_one_iff.mp hx₁
      · exact rcomm_eq_one_iff.mp hy₁
      · exact rcomm_eq_one_iff.mp hx₂
      · exact rcomm_eq_one_iff.mp hy₂
      · exact rcomm_eq_one_iff.mp hu
      · exact rcomm_eq_one_iff.mp hv
      · exact rcomm_eq_one_iff.mp hw
      · exact rcomm_eq_one_iff.mp hz
    | inv_of _ ih => rw [map_inv]; exact ih.inv_right
    | mul _ _ ihx ihy => rw [map_mul]; exact ihx.mul_right ihy
  have hrel : ∀ (i : Fin 46) (c d : MetacyclicThmAGroup m n r s),
      rcomm c d = (PresentedGroup.mk (metacyclicThmARelSet m n r s)
        (metacyclicThmARel m n r s i) : MetacyclicThmAGroup m n r s) → rcomm c d = 1 :=
    fun i _ _ h ↦ h.trans (mk_rel_eq_one i)
  refine ⟨
    hgen v
      (hrel 22 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 23 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 24 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 25 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 26 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 27 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 28 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 29 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      g,
    hgen w
      (hrel 30 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 31 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 32 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 33 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 34 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 35 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 36 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 37 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      g,
    hgen z
      (hrel 38 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 39 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 40 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 41 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 42 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 43 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 44 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      (hrel 45 _ _ (by dsimp only [metacyclicThmARel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
      g⟩

end MetacyclicThmAGroup

/-- Canonical homomorphism $\psi : M \to \nu(G)$ on `MetacyclicThmAGroup m n r s` sending
$(x_1, y_1, x_2, y_2) \mapsto (a, b, a^\varphi, b^\varphi)$ and
$(u, v, w, z) \mapsto ([a, b^\varphi], [a, a^\varphi], [b, b^\varphi],
[a, b^\varphi][b, a^\varphi])$. -/
def metacyclicThmAToNu {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicThmAGroup m n r s →* NuGroup (MetacyclicGroup m n r s) := by
  let G := MetacyclicGroup m n r s
  let a : G := MetacyclicGroup.genA
  let b : G := MetacyclicGroup.genB
  let vals : Fin 8 → NuGroup G :=
    ![NuGroup.inlHom a, NuGroup.inlHom b, NuGroup.inrHom a, NuGroup.inrHom b,
      nuComm a b, nuComm a a, nuComm b b, nuComm a b * nuComm b a]
  have hval0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 8)) = NuGroup.inlHom a := by simp [vals]
  have hval1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 8)) = NuGroup.inlHom b := by simp [vals]
  have hval2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 8)) = NuGroup.inrHom a := by simp [vals]
  have hval3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 8)) = NuGroup.inrHom b := by simp [vals]
  have hval4 : FreeGroup.lift vals (FreeGroup.of (4 : Fin 8)) = nuComm a b := by simp [vals]
  have hval5 : FreeGroup.lift vals (FreeGroup.of (5 : Fin 8)) = nuComm a a := by simp [vals]
  have hval6 : FreeGroup.lift vals (FreeGroup.of (6 : Fin 8)) = nuComm b b := by simp [vals]
  have hval7 : FreeGroup.lift vals (FreeGroup.of (7 : Fin 8)) = nuComm a b * nuComm b a := by
    simp [vals]
  refine MetacyclicThmAGroup.lift
    (NuGroup.inlHom a) (NuGroup.inlHom b) (NuGroup.inrHom a) (NuGroup.inrHom b)
    (nuComm a b) (nuComm a a) (nuComm b b) (nuComm a b * nuComm b a) (fun i ↦ ?_)
  fin_cases i
  all_goals dsimp only [metacyclicThmARel]
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 8) ^ m) = 1
    simp only [map_pow, hval0]; rw [← map_pow, MetacyclicGroup.genA_pow_m, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 8) ^ m) = 1
    simp only [map_pow, hval2]; rw [← map_pow, MetacyclicGroup.genA_pow_m, map_one]
  · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 8) ^ n * (FreeGroup.of (0 : Fin 8) ^ s)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hval1, hval0]
    rw [← map_pow, ← map_pow, MetacyclicGroup.genB_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 8) ^ n * (FreeGroup.of (2 : Fin 8) ^ s)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hval3, hval2]
    rw [← map_pow, ← map_pow, MetacyclicGroup.genB_pow_n, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (0 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    simp only [map_mul, map_inv, map_zpow, map_rcomm, hval0, hval1]
    rw [← map_rcomm, rcomm_def]
    dsimp only [a, b]
    rw [MetacyclicGroup.rcomm_genA_genB, map_zpow, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (2 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (2 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    simp only [map_mul, map_inv, map_zpow, map_rcomm, hval2, hval3]
    rw [← map_rcomm, rcomm_def]
    dsimp only [a, b]
    rw [MetacyclicGroup.rcomm_genA_genB, map_zpow, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    simp only [map_mul, map_inv, map_rcomm, hval0, hval3, hval4, ← nuComm_def, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (5 : Fin 8))⁻¹) = 1
    simp only [map_mul, map_inv, map_rcomm, hval0, hval2, hval5, ← nuComm_def, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (6 : Fin 8))⁻¹) = 1
    simp only [map_mul, map_inv, map_rcomm, hval1, hval3, hval6, ← nuComm_def, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      ((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8))⁻¹) = 1
    simp only [map_mul, map_inv, map_rcomm, hval1, hval2, hval4, hval7, ← nuComm_def]; group
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ _) = 1
    simp only [map_pow, hval5]
    exact MetacyclicGroup.nuComm_genA_self_pow_gcd_eq_one hodd hn hrn hsr
  · change FreeGroup.lift vals (FreeGroup.of (6 : Fin 8) ^ _) = 1
    simp only [map_pow, hval6]
    exact MetacyclicGroup.nuComm_genB_self_pow_mul_gcd_eq_one hodd hn hrn hsr
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ s * (FreeGroup.of (6 : Fin 8) ^ n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hval4, hval6]
    have h := MetacyclicGroup.nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
    rw [h.1, h.2.1, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8)) ^ s *
      (FreeGroup.of (6 : Fin 8) ^ n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hval4, hval7, hval6]
    have h := MetacyclicGroup.nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
    rw [show (nuComm a b)⁻¹ * (nuComm a b * nuComm b a) = nuComm b a by group, h.2.1,
      mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ s *
      (FreeGroup.of (4 : Fin 8) ^ emFunc m r n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_zpow, hval5, hval4]
    have h := MetacyclicGroup.nuComm_genA_genB_zpow_emFunc_n_eq hodd hn hrn hsr
    rw [h.1, h.2.1, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8)) ^
      emFunc m r n * (FreeGroup.of (4 : Fin 8) ^ emFunc m r n)⁻¹) = 1
    simp only [map_mul, map_inv, map_zpow, hval4, hval7]
    have h := MetacyclicGroup.nuComm_genA_genB_zpow_emFunc_n_eq hodd hn hrn hsr
    rw [show (nuComm a b)⁻¹ * (nuComm a b * nuComm b a) = nuComm b a by group, h.1,
      mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ _) = 1
    simp only [map_pow, hval4]
    rw [← orderOf_genB_eq_metacyclicOrderB hodd.pos hn hrn hsr]
    exact MetacyclicGroup.nuComm_genA_genB_pow_gcd_eq_one hodd hn hrn hsr
  · change FreeGroup.lift vals (FreeGroup.of (7 : Fin 8) ^ _) = 1
    simp only [map_pow, hval7]
    have h := MetacyclicGroup.nuComm_genA_genB_mul_swap_pow_gcd_eq_one hodd hn hrn hsr
    rw [MetacyclicGroup.orderOf_abelianization_genA hodd.pos hn hrn hsr,
      MetacyclicGroup.orderOf_abelianization_genB hodd.pos hn hrn hsr] at h
    simpa only [Nat.gcd_comm (s * metacyclicK m n r s)] using h
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (0 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    simp only [map_mul, map_inv, map_rconj, hval4, hval0]
    rw [(MetacyclicGroup.rconj_nuComm_genA_genB_genA_eq_self hodd hn hrn hsr).1, mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    simp only [map_mul, map_inv, map_rconj, hval4, hval2]
    rw [(MetacyclicGroup.rconj_nuComm_genA_genB_genA_eq_self hodd hn hrn hsr).2, mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_rconj, hval4, hval1]
    rw [(MetacyclicGroup.rconj_nuComm_genA_genB_genB_eq_pow_r hodd hn hrn hsr).1, mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_rconj, hval4, hval3]
    rw [(MetacyclicGroup.rconj_nuComm_genA_genB_genB_eq_pow_r hodd hn hrn hsr).2, mul_inv_cancel]
  all_goals
    change FreeGroup.lift vals (rcomm _ _) = 1
    simp only [map_rcomm, hval0, hval1, hval2, hval3, hval4, hval5, hval6, hval7, rcomm_eq_one_iff]
    first
    | exact (nuComm_self_mem_center a).comm _
    | exact ((nuComm_self_mem_center a).comm _).symm
    | exact (nuComm_self_mem_center b).comm _
    | exact ((nuComm_self_mem_center b).comm _).symm
    | exact (nuComm_mul_nuComm_swap_mem_center a b).comm _

@[simp] theorem metacyclicThmAToNu_x₁ {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.x₁ =
      NuGroup.inlHom MetacyclicGroup.genA := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_x₁ ..

@[simp] theorem metacyclicThmAToNu_y₁ {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.y₁ =
      NuGroup.inlHom MetacyclicGroup.genB := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_y₁ ..

@[simp] theorem metacyclicThmAToNu_x₂ {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.x₂ =
      NuGroup.inrHom MetacyclicGroup.genA := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_x₂ ..

@[simp] theorem metacyclicThmAToNu_y₂ {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.y₂ =
      NuGroup.inrHom MetacyclicGroup.genB := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_y₂ ..

@[simp] theorem metacyclicThmAToNu_u {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.u =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genB := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_u ..

@[simp] theorem metacyclicThmAToNu_v {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.v =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genA := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_v ..

@[simp] theorem metacyclicThmAToNu_w {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.w =
      nuComm MetacyclicGroup.genB MetacyclicGroup.genB := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_w ..

@[simp] theorem metacyclicThmAToNu_z {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    metacyclicThmAToNu hodd hn hrn hsr MetacyclicThmAGroup.z =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genB *
        nuComm MetacyclicGroup.genB MetacyclicGroup.genA := by
  unfold metacyclicThmAToNu; exact MetacyclicThmAGroup.lift_z ..

/-- The canonical homomorphism `metacyclicThmAToNu` (`ψ : M → ν(G)`) is surjective. -/
theorem metacyclicThmAToNu_surjective {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Function.Surjective (metacyclicThmAToNu hodd hn hrn hsr) := by
  let G := MetacyclicGroup m n r s
  let f := metacyclicThmAToNu hodd hn hrn hsr
  let R := MonoidHom.range f
  have hgenG : Subgroup.closure ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) = ⊤ := by
    let S : Subgroup G := Subgroup.closure {MetacyclicGroup.genA, MetacyclicGroup.genB}
    let φ : G →* S := MetacyclicGroup.lift
      ⟨MetacyclicGroup.genA, Subgroup.subset_closure (by simp)⟩
      ⟨MetacyclicGroup.genB, Subgroup.subset_closure (by simp)⟩
      (Subtype.ext MetacyclicGroup.genA_pow_m)
      (Subtype.ext MetacyclicGroup.genB_pow_n)
      (Subtype.ext MetacyclicGroup.conj_genA_genB)
    have hcomp : S.subtype.comp φ = MonoidHom.id G := by
      refine MetacyclicGroup.hom_ext ?_ ?_
      · simp [φ]; rfl
      · simp [φ]; rfl
    rw [eq_top_iff]
    intro g _
    have hg : S.subtype (φ g) = g := DFunLike.congr_fun hcomp g
    rw [← hg]
    exact (φ g).2
  have hinl : ∀ g : G, NuGroup.inlHom g ∈ R := by
    have hle : Subgroup.closure ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) ≤
        R.comap NuGroup.inlHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨MetacyclicThmAGroup.x₁, by
          dsimp only [f]
          unfold metacyclicThmAToNu MetacyclicThmAGroup.lift MetacyclicThmAGroup.x₁
          exact PresentedGroup.toGroup.of _⟩
      · exact ⟨MetacyclicThmAGroup.y₁, by
          dsimp only [f]
          unfold metacyclicThmAToNu MetacyclicThmAGroup.lift MetacyclicThmAGroup.y₁
          exact PresentedGroup.toGroup.of _⟩
    rw [hgenG] at hle
    exact fun g ↦ hle (Subgroup.mem_top g)
  have hinr : ∀ g : G, NuGroup.inrHom g ∈ R := by
    have hle : Subgroup.closure ({MetacyclicGroup.genA, MetacyclicGroup.genB} : Set G) ≤
        R.comap NuGroup.inrHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨MetacyclicThmAGroup.x₂, by
          dsimp only [f]
          unfold metacyclicThmAToNu MetacyclicThmAGroup.lift MetacyclicThmAGroup.x₂
          exact PresentedGroup.toGroup.of _⟩
      · exact ⟨MetacyclicThmAGroup.y₂, by
          dsimp only [f]
          unfold metacyclicThmAToNu MetacyclicThmAGroup.lift MetacyclicThmAGroup.y₂
          exact PresentedGroup.toGroup.of _⟩
    rw [hgenG] at hle
    exact fun g ↦ hle (Subgroup.mem_top g)
  let φ : NuGroup G →* R :=
    NuGroup.lift (NuGroup.inlHom.codRestrict R hinl) (NuGroup.inrHom.codRestrict R hinr)
      (fun g₁ g₂ g₃ ↦ Subtype.ext (rconj_nuComm_inl g₁ g₂ g₃))
      (fun g₁ g₂ g₃ ↦ Subtype.ext (rconj_nuComm_inr g₁ g₂ g₃))
  have hcomp : R.subtype.comp φ = MonoidHom.id (NuGroup G) := by
    refine NuGroup.hom_ext (fun g ↦ ?_) (fun g ↦ ?_)
    · simp [φ]
    · simp [φ]
  intro x
  have hx : R.subtype (φ x) = x := DFunLike.congr_fun hcomp x
  exact MonoidHom.mem_range.mp (hx ▸ (φ x).2)

/-! ### 2. Four-Generator Presentation $A$ of $G \otimes G$ (`cor: nats`) -/

/-- Indexed list of the 14 defining relators on 4 generators
$0 \mapsto u, 1 \mapsto v, 2 \mapsto w, 3 \mapsto z$ for the abelian presentation $A$ of
$G \otimes G$ on $G = g(a, b; m, n, r, s)$. -/
@[expose] def metacyclicTensorRel (m n r s : ℕ) : Fin 14 → FreeGroup (Fin 4) :=
  let u : FreeGroup (Fin 4) := FreeGroup.of 0
  let v : FreeGroup (Fin 4) := FreeGroup.of 1
  let w : FreeGroup (Fin 4) := FreeGroup.of 2
  let z : FreeGroup (Fin 4) := FreeGroup.of 3
  let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
  let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
  let ob := metacyclicOrderB m n s
  let k := metacyclicK m n r s
  let expU := Nat.gcd m (Nat.gcd (emFunc m r ob).natAbs (s * k))
  let expZ := Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (s * k) (emFunc m r ob').natAbs))
  ![u ^ expU,
    v ^ oa',
    z ^ expZ,
    w ^ (n * Nat.gcd k ((r : ℤ) - 1).natAbs),
    u ^ s * (w ^ n)⁻¹,
    (u⁻¹ * z) ^ s * (w ^ n)⁻¹,
    u ^ emFunc m r n * (v ^ s)⁻¹,
    (u⁻¹ * z) ^ emFunc m r n * (v ^ s)⁻¹,
    rcomm u v,
    rcomm u w,
    rcomm u z,
    rcomm v w,
    rcomm v z,
    rcomm w z]

/-- Relator set `Set.range (metacyclicTensorRel m n r s)` for the 4-generator abelian presentation
$A$ of $G \otimes G$ on $G = g(a, b; m, n, r, s)$. -/
def metacyclicTensorRelSet (m n r s : ℕ) : Set (FreeGroup (Fin 4)) :=
  Set.range (metacyclicTensorRel m n r s)

/-- The 4-generator presented abelian group $A = \langle u, v, w, z \mid \dots \rangle$ for
$G \otimes G$ on $G = g(a, b; m, n, r, s)$. -/
def MetacyclicTensorGroup (m n r s : ℕ) : Type :=
  PresentedGroup (metacyclicTensorRelSet m n r s)
deriving Group, Inhabited

namespace MetacyclicTensorGroup

/-- Generator $u$ (corresponding to $[a, b^\varphi]$) of `MetacyclicTensorGroup m n r s`. -/
def u {m n r s : ℕ} : MetacyclicTensorGroup m n r s := PresentedGroup.of (0 : Fin 4)

/-- Generator $v$ (corresponding to $[a, a^\varphi]$) of `MetacyclicTensorGroup m n r s`. -/
def v {m n r s : ℕ} : MetacyclicTensorGroup m n r s := PresentedGroup.of (1 : Fin 4)

/-- Generator $w$ (corresponding to $[b, b^\varphi]$) of `MetacyclicTensorGroup m n r s`. -/
def w {m n r s : ℕ} : MetacyclicTensorGroup m n r s := PresentedGroup.of (2 : Fin 4)

/-- Generator $z$ (corresponding to $[a, b^\varphi][b, a^\varphi]$) of
`MetacyclicTensorGroup m n r s`. -/
def z {m n r s : ℕ} : MetacyclicTensorGroup m n r s := PresentedGroup.of (3 : Fin 4)

private lemma mk_rel_eq_one {m n r s : ℕ} (i : Fin 14) :
    (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s i) :
      MetacyclicTensorGroup m n r s) = 1 :=
  PresentedGroup.one_of_mem ⟨i, rfl⟩

/-- Defining relation $u^{\gcd(m, |E_m(r, o(b))|, s k)} = 1$ in `MetacyclicTensorGroup`. -/
theorem u_pow_gcd {m n r s : ℕ} :
    (u : MetacyclicTensorGroup m n r s) ^
      Nat.gcd m (Nat.gcd (emFunc m r (metacyclicOrderB m n s)).natAbs
        (s * metacyclicK m n r s)) = 1 := by
  have h : (u : MetacyclicTensorGroup m n r s) ^
      Nat.gcd m (Nat.gcd (emFunc m r (metacyclicOrderB m n s)).natAbs
        (s * metacyclicK m n r s)) =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 0) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_pow]
    rfl
  exact h.trans (mk_rel_eq_one 0)

/-- Derived relation $u^m = 1$ in `MetacyclicTensorGroup`. -/
theorem u_pow_m {m n r s : ℕ} : (u : MetacyclicTensorGroup m n r s) ^ m = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_iff_pow_eq_one.mpr u_pow_gcd).trans (Nat.gcd_dvd_left _ _)

/-- Defining relation $v^{\gcd(m, |r - 1|)} = 1$ in `MetacyclicTensorGroup`. -/
theorem v_pow_gcd {m n r s : ℕ} :
    (v : MetacyclicTensorGroup m n r s) ^ Nat.gcd m ((r : ℤ) - 1).natAbs = 1 := by
  have h : (v : MetacyclicTensorGroup m n r s) ^ Nat.gcd m ((r : ℤ) - 1).natAbs =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 1) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_pow]
    rfl
  exact h.trans (mk_rel_eq_one 1)

/-- Derived relation $v^m = 1$ in `MetacyclicTensorGroup`. -/
theorem v_pow_m {m n r s : ℕ} : (v : MetacyclicTensorGroup m n r s) ^ m = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_iff_pow_eq_one.mpr v_pow_gcd).trans (Nat.gcd_dvd_left _ _)

/-- Derived relation $v^{r - 1} = 1$ in `MetacyclicTensorGroup`. -/
theorem v_zpow_sub_one {m n r s : ℕ} :
    (v : MetacyclicTensorGroup m n r s) ^ ((r : ℤ) - 1) = 1 := by
  rw [zpow_eq_one_iff_pow_natAbs_eq_one, ← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_iff_pow_eq_one.mpr v_pow_gcd).trans (Nat.gcd_dvd_right _ _)

/-- Defining relation $w^{n \gcd(k, |r - 1|)} = 1$ in `MetacyclicTensorGroup`. -/
theorem w_pow_mul_gcd {m n r s : ℕ} :
    (w : MetacyclicTensorGroup m n r s) ^
      (n * Nat.gcd (metacyclicK m n r s) ((r : ℤ) - 1).natAbs) = 1 := by
  have h : (w : MetacyclicTensorGroup m n r s) ^
      (n * Nat.gcd (metacyclicK m n r s) ((r : ℤ) - 1).natAbs) =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 3) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_pow]
    rfl
  exact h.trans (mk_rel_eq_one 3)

/-- Defining relation $z^{\gcd(o'(a), o'(b), s k, |E_m(r, o'(b))|)} = 1$ in
`MetacyclicTensorGroup`. -/
theorem z_pow_gcd {m n r s : ℕ} :
    let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
    let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
    (z : MetacyclicTensorGroup m n r s) ^
      Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (s * metacyclicK m n r s)
        (emFunc m r ob').natAbs)) = 1 := by
  have h : (let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
      let ob' := n * (Nat.gcd m (Nat.lcm s ((r : ℤ) - 1).natAbs) / Nat.gcd m s)
      (z : MetacyclicTensorGroup m n r s) ^
        Nat.gcd oa' (Nat.gcd ob' (Nat.gcd (s * metacyclicK m n r s)
          (emFunc m r ob').natAbs))) =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 2) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_pow]
    rfl
  exact h.trans (mk_rel_eq_one 2)

/-- Derived relation $z^m = 1$ in `MetacyclicTensorGroup`. -/
theorem z_pow_m {m n r s : ℕ} : (z : MetacyclicTensorGroup m n r s) ^ m = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact ((orderOf_dvd_iff_pow_eq_one.mpr z_pow_gcd).trans (Nat.gcd_dvd_left _ _)).trans
    (Nat.gcd_dvd_left _ _)

/-- Defining relation $u^s = w^n$ in `MetacyclicTensorGroup`. -/
theorem u_pow_s_eq_w_pow_n {m n r s : ℕ} :
    (u : MetacyclicTensorGroup m n r s) ^ s = w ^ n := by
  have h : (u : MetacyclicTensorGroup m n r s) ^ s * (w ^ n)⁻¹ =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 4) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_mul, map_inv, map_pow]
    rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 4))

/-- Defining relation $(u^{-1} z)^s = w^n$ in `MetacyclicTensorGroup`. -/
theorem u_inv_mul_z_pow_s_eq_w_pow_n {m n r s : ℕ} :
    ((u : MetacyclicTensorGroup m n r s)⁻¹ * z) ^ s = w ^ n := by
  have h : ((u : MetacyclicTensorGroup m n r s)⁻¹ * z) ^ s * (w ^ n)⁻¹ =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 5) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_mul, map_inv, map_pow]
    rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 5))

/-- Defining relation $u^{E_m(r, n)} = v^s$ in `MetacyclicTensorGroup`. -/
theorem u_zpow_emFunc_eq_v_pow_s {m n r s : ℕ} :
    (u : MetacyclicTensorGroup m n r s) ^ emFunc m r n = v ^ s := by
  have h : (u : MetacyclicTensorGroup m n r s) ^ emFunc m r n * (v ^ s)⁻¹ =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 6) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_mul, map_inv, map_pow, map_zpow]
    rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 6))

/-- Defining relation $(u^{-1} z)^{E_m(r, n)} = v^s$ in `MetacyclicTensorGroup`. -/
theorem u_inv_mul_z_zpow_emFunc_eq_v_pow_s {m n r s : ℕ} :
    ((u : MetacyclicTensorGroup m n r s)⁻¹ * z) ^ emFunc m r n = v ^ s := by
  have h : ((u : MetacyclicTensorGroup m n r s)⁻¹ * z) ^ emFunc m r n * (v ^ s)⁻¹ =
      (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 7) :
        MetacyclicTensorGroup m n r s) := by
    dsimp only [metacyclicTensorRel]
    simp only [Matrix.cons_val, map_mul, map_inv, map_zpow]
    rfl
  exact eq_of_mul_inv_eq_one (h.trans (mk_rel_eq_one 7))

/-- Multiplication in `MetacyclicTensorGroup m n r s` is commutative. -/
theorem mul_comm {m n r s : ℕ} (x y : MetacyclicTensorGroup m n r s) :
    x * y = y * x := by
  have hgen : ∀ x : MetacyclicTensorGroup m n r s,
      Commute u x ∧ Commute v x ∧ Commute w x ∧ Commute z x := by
    have huv : Commute (u : MetacyclicTensorGroup m n r s) v := rcomm_eq_one_iff.mp (by
      have h : rcomm (u : MetacyclicTensorGroup m n r s) v =
          (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 8) :
            MetacyclicTensorGroup m n r s) := by
        dsimp only [metacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
      exact h.trans (mk_rel_eq_one 8))
    have huw : Commute (u : MetacyclicTensorGroup m n r s) w := rcomm_eq_one_iff.mp (by
      have h : rcomm (u : MetacyclicTensorGroup m n r s) w =
          (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 9) :
            MetacyclicTensorGroup m n r s) := by
        dsimp only [metacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
      exact h.trans (mk_rel_eq_one 9))
    have huz : Commute (u : MetacyclicTensorGroup m n r s) z := rcomm_eq_one_iff.mp (by
      have h : rcomm (u : MetacyclicTensorGroup m n r s) z =
          (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 10) :
            MetacyclicTensorGroup m n r s) := by
        dsimp only [metacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
      exact h.trans (mk_rel_eq_one 10))
    have hvw : Commute (v : MetacyclicTensorGroup m n r s) w := rcomm_eq_one_iff.mp (by
      have h : rcomm (v : MetacyclicTensorGroup m n r s) w =
          (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 11) :
            MetacyclicTensorGroup m n r s) := by
        dsimp only [metacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
      exact h.trans (mk_rel_eq_one 11))
    have hvz : Commute (v : MetacyclicTensorGroup m n r s) z := rcomm_eq_one_iff.mp (by
      have h : rcomm (v : MetacyclicTensorGroup m n r s) z =
          (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 12) :
            MetacyclicTensorGroup m n r s) := by
        dsimp only [metacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
      exact h.trans (mk_rel_eq_one 12))
    have hwz : Commute (w : MetacyclicTensorGroup m n r s) z := rcomm_eq_one_iff.mp (by
      have h : rcomm (w : MetacyclicTensorGroup m n r s) z =
          (PresentedGroup.mk (metacyclicTensorRelSet m n r s) (metacyclicTensorRel m n r s 13) :
            MetacyclicTensorGroup m n r s) := by
        dsimp only [metacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
      exact h.trans (mk_rel_eq_one 13))
    intro x
    refine PresentedGroup.induction_on
      (C := fun x : MetacyclicTensorGroup m n r s ↦
        Commute u x ∧ Commute v x ∧ Commute w x ∧ Commute z x) x ?_
    intro word
    induction word using FreeGroup.induction_on with
    | one =>
      rw [map_one]
      exact ⟨Commute.one_right _, Commute.one_right _,
        Commute.one_right _, Commute.one_right _⟩
    | of i =>
      fin_cases i
      · exact ⟨Commute.refl _, huv.symm, huw.symm, huz.symm⟩
      · exact ⟨huv, Commute.refl _, hvw.symm, hvz.symm⟩
      · exact ⟨huw, hvw, Commute.refl _, hwz.symm⟩
      · exact ⟨huz, hvz, hwz, Commute.refl _⟩
    | inv_of _ ih =>
      rw [map_inv]
      exact ⟨ih.1.inv_right, ih.2.1.inv_right, ih.2.2.1.inv_right, ih.2.2.2.inv_right⟩
    | mul _ _ ihx ihy =>
      rw [map_mul]
      exact ⟨ihx.1.mul_right ihy.1, ihx.2.1.mul_right ihy.2.1,
        ihx.2.2.1.mul_right ihy.2.2.1, ihx.2.2.2.mul_right ihy.2.2.2⟩
  suffices Commute x y from this.eq
  refine PresentedGroup.induction_on
    (C := fun y : MetacyclicTensorGroup m n r s ↦ Commute x y) y ?_
  intro word
  induction word using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_right x
  | of i =>
    fin_cases i
    · exact (hgen x).1.symm
    · exact (hgen x).2.1.symm
    · exact (hgen x).2.2.1.symm
    · exact (hgen x).2.2.2.symm
  | inv_of _ ih => rw [map_inv]; exact ih.inv_right
  | mul _ _ ihx ihy => rw [map_mul]; exact ihx.mul_right ihy

/-- `MetacyclicTensorGroup m n r s` is an abelian group (`CommGroup`). -/
instance instCommGroup (m n r s : ℕ) : CommGroup (MetacyclicTensorGroup m n r s) where
  mul_comm := mul_comm

/-- Universal property of `MetacyclicTensorGroup m n r s` on the 4 generators $(u, v, w, z)$. -/
def lift {m n r s : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H)
    (hrels : ∀ i : Fin 14,
      FreeGroup.lift ![vu, vv, vw, vz] (metacyclicTensorRel m n r s i) = 1) :
    MetacyclicTensorGroup m n r s →* H :=
  PresentedGroup.toGroup (f := ![vu, vv, vw, vz]) <| by
    rintro _ ⟨i, rfl⟩
    exact hrels i

@[simp] theorem lift_u {m n r s : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vu vv vw vz hrels u = vu :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_v {m n r s : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vu vv vw vz hrels v = vv :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_w {m n r s : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vu vv vw vz hrels w = vw :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_z {m n r s : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) (r := r) (s := s) vu vv vw vz hrels z = vz :=
  PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `MetacyclicTensorGroup m n r s` on the 4 generators. -/
@[ext]
theorem hom_ext {m n r s : ℕ} {H : Type*} [Group H]
    {f g : MetacyclicTensorGroup m n r s →* H}
    (hu : f u = g u) (hv : f v = g v) (hw : f w = g w) (hz : f z = g z) :
    f = g := by
  refine PresentedGroup.ext fun i ↦ ?_
  fin_cases i <;> assumption

end MetacyclicTensorGroup

/-- Canonical homomorphism $\psi_A : A \to \Upsilon(G)$ on `MetacyclicTensorGroup m n r s`
sending $(u, v, w, z) \mapsto ([a, b^\varphi], [a, a^\varphi], [b, b^\varphi],
[a, b^\varphi][b, a^\varphi])$. -/
def metacyclicTensorToUpsilon {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    MetacyclicTensorGroup m n r s →* upsilonSubgroup (MetacyclicGroup m n r s) := by
  let G := MetacyclicGroup m n r s
  let a : G := MetacyclicGroup.genA
  let b : G := MetacyclicGroup.genB
  let vu : upsilonSubgroup G := ⟨nuComm a b, nuComm_mem_upsilonSubgroup a b⟩
  let vv : upsilonSubgroup G := ⟨nuComm a a, nuComm_mem_upsilonSubgroup a a⟩
  let vw : upsilonSubgroup G := ⟨nuComm b b, nuComm_mem_upsilonSubgroup b b⟩
  let vz : upsilonSubgroup G :=
    ⟨nuComm a b * nuComm b a,
      Subgroup.mul_mem _ (nuComm_mem_upsilonSubgroup a b) (nuComm_mem_upsilonSubgroup b a)⟩
  let vals : Fin 4 → upsilonSubgroup G := ![vu, vv, vw, vz]
  have hval0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 4)) = vu := by simp [vals]
  have hval1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 4)) = vv := by simp [vals]
  have hval2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 4)) = vw := by simp [vals]
  have hval3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 4)) = vz := by simp [vals]
  refine MetacyclicTensorGroup.lift vu vv vw vz (fun i ↦ ?_)
  fin_cases i
  all_goals dsimp only [metacyclicTensorRel]
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ _) = 1
    simp only [map_pow, hval0, Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one, vu]
    rw [← orderOf_genB_eq_metacyclicOrderB hodd.pos hn hrn hsr]
    exact MetacyclicGroup.nuComm_genA_genB_pow_gcd_eq_one hodd hn hrn hsr
  · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 4) ^ _) = 1
    simp only [map_pow, hval1, Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one, vv]
    exact MetacyclicGroup.nuComm_genA_self_pow_gcd_eq_one hodd hn hrn hsr
  · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 4) ^ _) = 1
    simp only [map_pow, hval3, Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one, vz]
    have h := MetacyclicGroup.nuComm_genA_genB_mul_swap_pow_gcd_eq_one hodd hn hrn hsr
    rw [MetacyclicGroup.orderOf_abelianization_genA hodd.pos hn hrn hsr,
      MetacyclicGroup.orderOf_abelianization_genB hodd.pos hn hrn hsr] at h
    simpa only [Nat.gcd_comm (s * metacyclicK m n r s)] using h
  · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 4) ^ _) = 1
    simp only [map_pow, hval2, Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one, vw]
    exact MetacyclicGroup.nuComm_genB_self_pow_mul_gcd_eq_one hodd hn hrn hsr
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ s *
      (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hval0, hval2, Subtype.ext_iff,
      Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, Subgroup.coe_one, vu, vw]
    have h := MetacyclicGroup.nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
    rw [h.1, h.2.1, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^ s *
      (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hval0, hval3, hval2, Subtype.ext_iff,
      Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, Subgroup.coe_one, vu, vz, vw]
    have h := MetacyclicGroup.nuComm_genA_genB_pow_s_eq hodd hn hrn hsr
    rw [show (nuComm a b)⁻¹ * (nuComm a b * nuComm b a) = nuComm b a by group, h.2.1,
      mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ emFunc m r n *
      (FreeGroup.of (1 : Fin 4) ^ s)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_zpow, hval0, hval1, Subtype.ext_iff,
      Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, Subgroup.coe_zpow, Subgroup.coe_one,
      vu, vv]
    have h := MetacyclicGroup.nuComm_genA_genB_zpow_emFunc_n_eq hodd hn hrn hsr
    rw [h.1, h.2.1, mul_inv_cancel]
  · change FreeGroup.lift vals (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^
      emFunc m r n * (FreeGroup.of (1 : Fin 4) ^ s)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, map_zpow, hval0, hval3, hval1, Subtype.ext_iff,
      Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, Subgroup.coe_zpow, Subgroup.coe_one,
      vu, vz, vv]
    have h := MetacyclicGroup.nuComm_genA_genB_zpow_emFunc_n_eq hodd hn hrn hsr
    rw [show (nuComm a b)⁻¹ * (nuComm a b * nuComm b a) = nuComm b a by group, h.2.1,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 4)) (FreeGroup.of (1 : Fin 4))) = 1
    simp only [map_rcomm, hval0, hval1, rcomm_eq_one_iff]; ext
    exact ((nuComm_self_mem_center a).comm _).symm
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 4)) (FreeGroup.of (2 : Fin 4))) = 1
    simp only [map_rcomm, hval0, hval2, rcomm_eq_one_iff]; ext
    exact ((nuComm_self_mem_center b).comm _).symm
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 4)) (FreeGroup.of (3 : Fin 4))) = 1
    simp only [map_rcomm, hval0, hval3, rcomm_eq_one_iff]; ext
    exact ((nuComm_mul_nuComm_swap_mem_center a b).comm _).symm
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 4)) (FreeGroup.of (2 : Fin 4))) = 1
    simp only [map_rcomm, hval1, hval2, rcomm_eq_one_iff]; ext
    exact (nuComm_self_mem_center a).comm _
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 4)) (FreeGroup.of (3 : Fin 4))) = 1
    simp only [map_rcomm, hval1, hval3, rcomm_eq_one_iff]; ext
    exact (nuComm_self_mem_center a).comm _
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (2 : Fin 4)) (FreeGroup.of (3 : Fin 4))) = 1
    simp only [map_rcomm, hval2, hval3, rcomm_eq_one_iff]; ext
    exact (nuComm_self_mem_center b).comm _

@[simp] theorem metacyclicTensorToUpsilon_u {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorToUpsilon hodd hn hrn hsr MetacyclicTensorGroup.u).1 =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genB := by
  unfold metacyclicTensorToUpsilon; exact congrArg Subtype.val (MetacyclicTensorGroup.lift_u ..)

@[simp] theorem metacyclicTensorToUpsilon_v {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorToUpsilon hodd hn hrn hsr MetacyclicTensorGroup.v).1 =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genA := by
  unfold metacyclicTensorToUpsilon; exact congrArg Subtype.val (MetacyclicTensorGroup.lift_v ..)

@[simp] theorem metacyclicTensorToUpsilon_w {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorToUpsilon hodd hn hrn hsr MetacyclicTensorGroup.w).1 =
      nuComm MetacyclicGroup.genB MetacyclicGroup.genB := by
  unfold metacyclicTensorToUpsilon; exact congrArg Subtype.val (MetacyclicTensorGroup.lift_w ..)

@[simp] theorem metacyclicTensorToUpsilon_z {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    (metacyclicTensorToUpsilon hodd hn hrn hsr MetacyclicTensorGroup.z).1 =
      nuComm MetacyclicGroup.genA MetacyclicGroup.genB *
        nuComm MetacyclicGroup.genB MetacyclicGroup.genA := by
  unfold metacyclicTensorToUpsilon; exact congrArg Subtype.val (MetacyclicTensorGroup.lift_z ..)

/-- The canonical homomorphism `metacyclicTensorToUpsilon` (`ψ_A : A → Υ(G)`) is surjective. -/
theorem metacyclicTensorToUpsilon_surjective {m n r s : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (hsr : (m : ℤ) ∣ (s : ℤ) * ((r : ℤ) - 1)) :
    Function.Surjective (metacyclicTensorToUpsilon hodd hn hrn hsr) := by
  let G := MetacyclicGroup m n r s
  let a : G := MetacyclicGroup.genA
  let b : G := MetacyclicGroup.genB
  let f := metacyclicTensorToUpsilon hodd hn hrn hsr
  have hrange : Subgroup.map (upsilonSubgroup G).subtype (MonoidHom.range f) =
      upsilonSubgroup G := by
    apply le_antisymm
    · rintro _ ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    · rw (occs := [1]) [upsilonSubgroup_metacyclic_eq_closure hodd.pos hn, Subgroup.closure_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨⟨nuComm a a, nuComm_mem_upsilonSubgroup a a⟩,
          ⟨MetacyclicTensorGroup.v, by
            dsimp only [f]
            unfold metacyclicTensorToUpsilon MetacyclicTensorGroup.lift MetacyclicTensorGroup.v
            exact PresentedGroup.toGroup.of _⟩, rfl⟩
      · exact ⟨⟨nuComm a b, nuComm_mem_upsilonSubgroup a b⟩,
          ⟨MetacyclicTensorGroup.u, by
            dsimp only [f]
            unfold metacyclicTensorToUpsilon MetacyclicTensorGroup.lift MetacyclicTensorGroup.u
            exact PresentedGroup.toGroup.of _⟩, rfl⟩
      · exact ⟨⟨nuComm b a, nuComm_mem_upsilonSubgroup b a⟩,
          ⟨MetacyclicTensorGroup.u⁻¹ * MetacyclicTensorGroup.z, by
            have hu : f MetacyclicTensorGroup.u =
                ⟨nuComm a b, nuComm_mem_upsilonSubgroup a b⟩ := by
              dsimp only [f]
              unfold metacyclicTensorToUpsilon MetacyclicTensorGroup.lift MetacyclicTensorGroup.u
              exact PresentedGroup.toGroup.of _
            have hz : f MetacyclicTensorGroup.z =
                ⟨nuComm a b * nuComm b a,
                  Subgroup.mul_mem _ (nuComm_mem_upsilonSubgroup a b)
                    (nuComm_mem_upsilonSubgroup b a)⟩ := by
              dsimp only [f]
              unfold metacyclicTensorToUpsilon MetacyclicTensorGroup.lift MetacyclicTensorGroup.z
              exact PresentedGroup.toGroup.of _
            rw [map_mul, map_inv, hu, hz]
            ext
            simp⟩, rfl⟩
      · exact ⟨⟨nuComm b b, nuComm_mem_upsilonSubgroup b b⟩,
          ⟨MetacyclicTensorGroup.w, by
            dsimp only [f]
            unfold metacyclicTensorToUpsilon MetacyclicTensorGroup.lift MetacyclicTensorGroup.w
            exact PresentedGroup.toGroup.of _⟩, rfl⟩
  rintro ⟨y, hy⟩
  have hy' : y ∈ Subgroup.map (upsilonSubgroup G).subtype (MonoidHom.range f) := hrange.symm ▸ hy
  rcases hy' with ⟨y0, ⟨x, rfl⟩, hxy⟩
  exact ⟨x, Subtype.ext hxy⟩

end Papers.arxiv_2510_16178
