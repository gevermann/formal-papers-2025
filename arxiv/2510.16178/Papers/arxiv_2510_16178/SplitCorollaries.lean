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

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2510_16178.ExteriorAndSchur

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split Metacyclic Specializations, Canonical Semidirect Bridge, and Concrete Witnesses

This module formalizes the split metacyclic specializations $G = g(a, b; m, n, m - 1, 0)$ ($m$ odd)
in Section 4 of `arXiv:2510.16178`, bridges `MetacyclicGroup m n r 0` to the canonical
`SplitMetacyclicGroup` carrier from `PaperLib`, and provides concrete non-vacuity and
source-discrepancy checks under standard Lean axioms:
1. Arithmetic identities for odd $m$ and $r = m - 1$: $\gcd(m, |(m - 1) - 1|) = 1$,
   $\gcd(m, m - 2) = 1$, and $m \mid E_m(m - 1, n)$ whenever $(m - 1)^n \equiv 1 \pmod m$.
2. The 8-generator split presentation of $\nu(G)$, the 4-generator split presentation of
   $G \otimes G \simeq_* (\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/n\mathbb{Z})$, the cyclic
   presentation $G \wedge G \simeq_* \mathbb{Z}/m\mathbb{Z}$, and the Schur multiplier presentation
   $M(G) \simeq_+ \mathbb{Z}/\gcd(m, m - 2)\mathbb{Z}$ (hence trivial for odd $m$).
3. Canonical group isomorphism `metacyclicZeroMulEquivSplitMetacyclic` identifying
   `MetacyclicGroup m n r 0` with `SplitMetacyclicGroup m n u hu`.
4. Concrete non-vacuity theorems on $S_3 \cong g(a, b; 3, 2, 2, 0)$, Beyl's group
   $g(a, b; 9, 3, 4, 3)$, and the split 3-group $g(a, b; 9, 9, 4, 0)$ with nontrivial Schur
   multiplier, together with a concrete witness on $S_3$ for the $a^{a^\varphi} = a v$ vs. $a u$
   display typo in the proof of Theorem 4.7.

## Main declarations

- `Papers.arxiv_2510_16178.odd_gcd_sub_one_sub_one`,
  `Papers.arxiv_2510_16178.odd_gcd_sub_two`,
  `Papers.arxiv_2510_16178.dvd_emFunc_sub_one_of_odd`.
- `Papers.arxiv_2510_16178.splitMetacyclicNuRel`,
  `Papers.arxiv_2510_16178.splitMetacyclicNuRelSet`,
  `Papers.arxiv_2510_16178.SplitMetacyclicNuGroup`,
  `Papers.arxiv_2510_16178.splitMetacyclicNuMulEquivNu`.
- `Papers.arxiv_2510_16178.splitMetacyclicTensorRel`,
  `Papers.arxiv_2510_16178.splitMetacyclicTensorRelSet`,
  `Papers.arxiv_2510_16178.SplitMetacyclicTensorGroup`,
  `Papers.arxiv_2510_16178.splitMetacyclicTensorMulEquivProd`,
  `Papers.arxiv_2510_16178.splitMetacyclicTensorMulEquivTensorSquare`,
  `Papers.arxiv_2510_16178.splitMetacyclicTensorSquareMulEquivProd`.
- `Papers.arxiv_2510_16178.splitMetacyclicExteriorMulEquivZMod`,
  `Papers.arxiv_2510_16178.splitMetacyclicCanonicalExteriorMulEquivZMod`,
  `Papers.arxiv_2510_16178.splitMetacyclicExterior_orderOf_wmul`,
  `Papers.arxiv_2510_16178.splitMetacyclicSchurMultiplierAddEquivZMod`,
  `Papers.arxiv_2510_16178.splitMetacyclicSchurMultiplier_subsingleton`.
- `Papers.arxiv_2510_16178.splitMetacyclicUnit`,
  `Papers.arxiv_2510_16178.splitMetacyclicUnit_pow`,
  `Papers.arxiv_2510_16178.metacyclicZeroMulEquivSplitMetacyclic`.
- `Papers.arxiv_2510_16178.nonvacuity_S3_split`,
  `Papers.arxiv_2510_16178.nonvacuity_beyl_9_3_4_3`,
  `Papers.arxiv_2510_16178.nonvacuity_split_nontrivial_schur_9_9_4_0`,
  `Papers.arxiv_2510_16178.erratum_thr2_conj_genA_ne_mul_u`.

## Source correspondence

- Corollary 4.9 (, Section 4, lines 677–690):
  - Part (i): `splitMetacyclicNuRel`, `splitMetacyclicNuRelSet`, `SplitMetacyclicNuGroup`,
    `splitMetacyclicNuMulEquivNu`.
  - Part (ii): `splitMetacyclicTensorRel`, `splitMetacyclicTensorRelSet`,
    `SplitMetacyclicTensorGroup`, `splitMetacyclicTensorMulEquivProd`,
    `splitMetacyclicTensorMulEquivTensorSquare`, `splitMetacyclicTensorSquareMulEquivProd`.
  - Part (iii): `splitMetacyclicExteriorMulEquivZMod`,
    `splitMetacyclicCanonicalExteriorMulEquivZMod`, `splitMetacyclicExterior_orderOf_wmul`.
  - Part (iv): `splitMetacyclicSchurMultiplierAddEquivZMod`,
    `splitMetacyclicSchurMultiplier_subsingleton`.
- Split metacyclic dihedral/biderivation discussion (Section 2 & Section 4, lines 698–700):
  `splitMetacyclicUnit`, `splitMetacyclicUnit_pow`, `metacyclicZeroMulEquivSplitMetacyclic`.

## Formalization Notes

Line 658 in the proof of Theorem 4.7 prints $a^{a^\varphi} = a u$ instead of
$a^{a^\varphi} = a v$ in the intermediate presentation of $K$; `erratum_thr2_conj_genA_ne_mul_u`
verifies on $G = g(a, b; 3, 2, 2, 0) \cong S_3$ that $a^{a^\varphi} = a v$ and
$a^{a^\varphi} \ne a u$ in $\nu(G)$.
-/

public section

namespace Papers.arxiv_2510_16178

/-! ### 1. Arithmetic Specialization for $r = m - 1$ and $m$ Odd -/

/-- For any odd natural number $m$, $\gcd(m, |(m - 1) - 1|) = 1$. -/
theorem odd_gcd_sub_one_sub_one {m : ℕ} (hodd : Odd m) :
    Nat.gcd m (((m - 1 : ℕ) : ℤ) - 1).natAbs = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  rcases k with _ | k
  · norm_num
  · have hsub : (((2 * (k + 1) + 1 - 1 : ℕ) : ℤ) - 1).natAbs = 2 * k + 1 := by omega
    rw [hsub]
    have h1 := Nat.gcd_dvd_left (2 * (k + 1) + 1) (2 * k + 1)
    have h2 := Nat.gcd_dvd_right (2 * (k + 1) + 1) (2 * k + 1)
    have hdiff : Nat.gcd (2 * (k + 1) + 1) (2 * k + 1) ∣ 2 := by
      have hs := Nat.dvd_sub h1 h2; rwa [show 2 * (k + 1) + 1 - (2 * k + 1) = 2 by omega] at hs
    have hd1 : Nat.gcd (2 * (k + 1) + 1) (2 * k + 1) ∣ 1 := by
      have hs := Nat.dvd_sub h2 (dvd_mul_of_dvd_right hdiff k)
      rwa [show 2 * k + 1 - k * 2 = 1 by omega] at hs
    exact Nat.dvd_one.mp hd1

/-- For any odd natural number $m$, $\gcd(m, m - 2) = 1$. -/
theorem odd_gcd_sub_two {m : ℕ} (hodd : Odd m) :
    Nat.gcd m (m - 2) = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  rcases k with _ | k
  · norm_num
  · have hsub : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
    rw [hsub]
    have h1 := Nat.gcd_dvd_left (2 * (k + 1) + 1) (2 * k + 1)
    have h2 := Nat.gcd_dvd_right (2 * (k + 1) + 1) (2 * k + 1)
    have hdiff : Nat.gcd (2 * (k + 1) + 1) (2 * k + 1) ∣ 2 := by
      have hs := Nat.dvd_sub h1 h2; rwa [show 2 * (k + 1) + 1 - (2 * k + 1) = 2 by omega] at hs
    have hd1 : Nat.gcd (2 * (k + 1) + 1) (2 * k + 1) ∣ 1 := by
      have hs := Nat.dvd_sub h2 (dvd_mul_of_dvd_right hdiff k)
      rwa [show 2 * k + 1 - k * 2 = 1 by omega] at hs
    exact Nat.dvd_one.mp hd1

/-- For $m$ odd satisfying $(m - 1)^n \equiv 1 \pmod m$, $m$ divides $E_m(m - 1, n)$. -/
theorem dvd_emFunc_sub_one_of_odd {m n : ℕ} (hodd : Odd m)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    (m : ℤ) ∣ emFunc m ((m - 1 : ℕ) : ℤ) n := by
  let r : ℕ := m - 1
  have hmod : (r : ℤ) ^ n ≡ 1 [ZMOD m] := by exact_mod_cast hrn
  have hmul : ((r : ℤ) - 1) * emFunc m (r : ℤ) n = (r : ℤ) ^ n - 1 := by
    rw [emFunc_natCast, mul_comm, geom_sum_mul]
  have hdvd : (m : ℤ) ∣ ((r : ℤ) - 1) * emFunc m (r : ℤ) n := by
    rw [hmul]
    exact Int.modEq_iff_dvd.mp hmod.symm
  have hcop : IsCoprime (m : ℤ) ((r : ℤ) - 1) := by
    obtain ⟨k, rfl⟩ := hodd
    rcases k with _ | k
    · exact ⟨1, 0, by simp [r]⟩
    · have hr : (r : ℤ) - 1 = 2 * (k : ℤ) + 1 := by dsimp [r]; omega
      rw [hr]
      exact ⟨-(k : ℤ), (k : ℤ) + 1, by push_cast; ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma gcd_emFunc_sub_one_eq_self {m n : ℕ} (hodd : Odd m)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    Nat.gcd m (emFunc m ((m - 1 : ℕ) : ℤ) n).natAbs = m :=
  Nat.gcd_eq_left (Int.natCast_dvd.mp (dvd_emFunc_sub_one_of_odd hodd hrn))

private lemma metacyclicExteriorOrder_split {m n : ℕ} (hodd : Odd m)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    metacyclicExteriorOrder m n (m - 1) 0 = m := by
  rw [metacyclicExteriorOrder_def, Nat.gcd_zero_right]
  exact gcd_emFunc_sub_one_eq_self hodd hrn

private lemma metacyclicCommutatorOrder_split {m : ℕ} (hodd : Odd m) :
    metacyclicCommutatorOrder m (m - 1) = m := by
  rw [metacyclicCommutatorOrder_def, odd_gcd_sub_one_sub_one hodd, Nat.div_one]

/-! ### 2. Split 8-Generator Presentation of $\nu(G)$ for $G = g(a, b; m, n, m - 1, 0)$ -/

private lemma rcomm_eq_one_iff_commute {H : Type*} [Group H] {a b : H} :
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

/-- Indexed list of the 42 defining relators on 8 generators
$0 \mapsto a, 1 \mapsto b, 2 \mapsto a^\varphi, 3 \mapsto b^\varphi,
 4 \mapsto u, 5 \mapsto v, 6 \mapsto w, 7 \mapsto z$
for $\nu(G)$ on $G = g(a, b; m, n, m - 1, 0)$. -/
@[expose] def splitMetacyclicNuRel (m n : ℕ) : Fin 42 → FreeGroup (Fin 8) :=
  let a : FreeGroup (Fin 8) := FreeGroup.of 0
  let b : FreeGroup (Fin 8) := FreeGroup.of 1
  let af : FreeGroup (Fin 8) := FreeGroup.of 2
  let bf : FreeGroup (Fin 8) := FreeGroup.of 3
  let u : FreeGroup (Fin 8) := FreeGroup.of 4
  let v : FreeGroup (Fin 8) := FreeGroup.of 5
  let w : FreeGroup (Fin 8) := FreeGroup.of 6
  let z : FreeGroup (Fin 8) := FreeGroup.of 7
  let r : ℕ := m - 1
  let oa' := Nat.gcd m ((r : ℤ) - 1).natAbs
  let expZ := Nat.gcd m (Nat.gcd ((r : ℤ) - 1).natAbs
    (Nat.gcd n (emFunc m ((r : ℕ) : ℤ) n).natAbs))
  let expU := Nat.gcd m (emFunc m ((r : ℕ) : ℤ) n).natAbs
  ![a ^ m,
    af ^ m,
    b ^ n,
    bf ^ n,
    rcomm af bf * (af ^ ((r : ℤ) - 1))⁻¹,
    w ^ n,
    rcomm a bf * u⁻¹,
    rcomm a af * v⁻¹,
    rcomm b bf * w⁻¹,
    rcomm b af * (u⁻¹ * z)⁻¹,
    v ^ oa',
    z ^ expZ,
    rconj u a * (u * v ^ ((r : ℤ) - 1))⁻¹,
    rconj u af * (u * v ^ ((r : ℤ) - 1))⁻¹,
    rcomm a b * (a ^ ((r : ℤ) - 1))⁻¹,
    rconj u b * (u ^ r * v ^ (((r : ℤ) - 1) * (Nat.choose r 2 : ℤ)))⁻¹,
    rconj u bf * (u ^ r * v ^ (((r : ℤ) - 1) * (Nat.choose r 2 : ℤ)))⁻¹,
    u ^ expU,
    rcomm v a, rcomm v b, rcomm v af, rcomm v bf,
    rcomm v u, rcomm v v, rcomm v w, rcomm v z,
    rcomm w a, rcomm w b, rcomm w af, rcomm w bf,
    rcomm w u, rcomm w v, rcomm w w, rcomm w z,
    rcomm z a, rcomm z b, rcomm z af, rcomm z bf,
    rcomm z u, rcomm z v, rcomm z w, rcomm z z]

/-- Relator set `Set.range (splitMetacyclicNuRel m n)` for the 8-generator presentation of
$\nu(G)$ on $G = g(a, b; m, n, m - 1, 0)$. -/
def splitMetacyclicNuRelSet (m n : ℕ) : Set (FreeGroup (Fin 8)) :=
  Set.range (splitMetacyclicNuRel m n)

/-- The 8-generator presented group
$\langle a, b, a^\varphi, b^\varphi, u, v, w, z \mid \dots \rangle$ for $\nu(G)$ on
$G = g(a, b; m, n, m - 1, 0)$. -/
def SplitMetacyclicNuGroup (m n : ℕ) : Type :=
  PresentedGroup (splitMetacyclicNuRelSet m n)
deriving Group, Inhabited

namespace SplitMetacyclicNuGroup

/-- Generator $a$ of `SplitMetacyclicNuGroup m n`. -/
def a {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (0 : Fin 8)
/-- Generator $b$ of `SplitMetacyclicNuGroup m n`. -/
def b {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (1 : Fin 8)
/-- Generator $a^\varphi$ of `SplitMetacyclicNuGroup m n`. -/
def af {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (2 : Fin 8)
/-- Generator $b^\varphi$ of `SplitMetacyclicNuGroup m n`. -/
def bf {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (3 : Fin 8)
/-- Generator $u$ of `SplitMetacyclicNuGroup m n`. -/
def u {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (4 : Fin 8)
/-- Generator $v$ of `SplitMetacyclicNuGroup m n`. -/
def v {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (5 : Fin 8)
/-- Generator $w$ of `SplitMetacyclicNuGroup m n`. -/
def w {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (6 : Fin 8)
/-- Generator $z$ of `SplitMetacyclicNuGroup m n`. -/
def z {m n : ℕ} : SplitMetacyclicNuGroup m n := PresentedGroup.of (7 : Fin 8)

private lemma mk_rel {m n : ℕ} (i : Fin 42) :
    (PresentedGroup.mk (splitMetacyclicNuRelSet m n) (splitMetacyclicNuRel m n i) :
      SplitMetacyclicNuGroup m n) = 1 :=
  PresentedGroup.one_of_mem ⟨i, rfl⟩

/-- Universal property of `SplitMetacyclicNuGroup m n` on the 8 generators. -/
def lift {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H)
    (hrels : ∀ i : Fin 42,
      FreeGroup.lift ![va, vb, vaf, vbf, vu, vv, vw, vz] (splitMetacyclicNuRel m n i) = 1) :
    SplitMetacyclicNuGroup m n →* H :=
  PresentedGroup.toGroup (f := ![va, vb, vaf, vbf, vu, vv, vw, vz]) <| by
    rintro _ ⟨i, rfl⟩; exact hrels i

@[simp] theorem lift_a {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels a = va :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_b {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels b = vb :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_af {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels af = vaf :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_bf {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels bf = vbf :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_u {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels u = vu :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_v {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels v = vv :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_w {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels w = vw :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_z {m n : ℕ} {H : Type*} [Group H]
    (va vb vaf vbf vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) va vb vaf vbf vu vv vw vz hrels z = vz :=
  PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `SplitMetacyclicNuGroup m n`. -/
@[ext]
theorem hom_ext {m n : ℕ} {H : Type*} [Group H]
    {f g : SplitMetacyclicNuGroup m n →* H}
    (ha : f a = g a) (hb : f b = g b) (haf : f af = g af) (hbf : f bf = g bf)
    (hu : f u = g u) (hv : f v = g v) (hw : f w = g w) (hz : f z = g z) :
    f = g := by
  refine PresentedGroup.ext fun i ↦ ?_
  fin_cases i <;> assumption

private lemma a_pow_m {m n : ℕ} : (a : SplitMetacyclicNuGroup m n) ^ m = 1 := by
  have h : (a : SplitMetacyclicNuGroup m n) ^ m =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 0) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 0)

private lemma af_pow_m {m n : ℕ} : (af : SplitMetacyclicNuGroup m n) ^ m = 1 := by
  have h : (af : SplitMetacyclicNuGroup m n) ^ m =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 1) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 1)

private lemma b_pow_n {m n : ℕ} : (b : SplitMetacyclicNuGroup m n) ^ n = 1 := by
  have h : (b : SplitMetacyclicNuGroup m n) ^ n =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 2) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 2)

private lemma bf_pow_n {m n : ℕ} : (bf : SplitMetacyclicNuGroup m n) ^ n = 1 := by
  have h : (bf : SplitMetacyclicNuGroup m n) ^ n =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 3) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 3)

private lemma rcomm_af_bf {m n : ℕ} :
    rcomm (af : SplitMetacyclicNuGroup m n) bf = af ^ (((m - 1 : ℕ) : ℤ) - 1) := by
  have h := mk_rel (m := m) (n := n) 4
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_zpow, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

private lemma w_pow_n {m n : ℕ} : (w : SplitMetacyclicNuGroup m n) ^ n = 1 := by
  have h : (w : SplitMetacyclicNuGroup m n) ^ n =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 5) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 5)

private lemma rcomm_a_bf {m n : ℕ} : rcomm (a : SplitMetacyclicNuGroup m n) bf = u := by
  have h := mk_rel (m := m) (n := n) 6
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

private lemma rcomm_a_af {m n : ℕ} : rcomm (a : SplitMetacyclicNuGroup m n) af = v := by
  have h := mk_rel (m := m) (n := n) 7
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

private lemma rcomm_b_bf {m n : ℕ} : rcomm (b : SplitMetacyclicNuGroup m n) bf = w := by
  have h := mk_rel (m := m) (n := n) 8
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

private lemma rcomm_b_af {m n : ℕ} : rcomm (b : SplitMetacyclicNuGroup m n) af = u⁻¹ * z := by
  have h := mk_rel (m := m) (n := n) 9
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

private lemma v_eq_one {m n : ℕ} (hodd : Odd m) : (v : SplitMetacyclicNuGroup m n) = 1 := by
  have h : (v : SplitMetacyclicNuGroup m n) ^ Nat.gcd m (((m - 1 : ℕ) : ℤ) - 1).natAbs =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 10) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  have h1 := h.trans (mk_rel 10)
  rwa [odd_gcd_sub_one_sub_one hodd, pow_one] at h1

private lemma z_eq_one {m n : ℕ} (hodd : Odd m) : (z : SplitMetacyclicNuGroup m n) = 1 := by
  let expZ := Nat.gcd m (Nat.gcd (((m - 1 : ℕ) : ℤ) - 1).natAbs
    (Nat.gcd n (emFunc m ((m - 1 : ℕ) : ℤ) n).natAbs))
  have h : (z : SplitMetacyclicNuGroup m n) ^ expZ =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 11) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  have h1 := h.trans (mk_rel 11)
  have hexpZ : expZ = 1 := by
    apply Nat.dvd_one.mp
    rw [← odd_gcd_sub_one_sub_one hodd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  rwa [hexpZ, pow_one] at h1

private lemma rconj_u_a_of_odd {m n : ℕ} (hodd : Odd m) :
    rconj (u : SplitMetacyclicNuGroup m n) a = u := by
  have h := mk_rel (m := m) (n := n) 12
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_zpow, map_rconj] at h
  have h2 : rconj (u : SplitMetacyclicNuGroup m n) a =
      u * v ^ (((m - 1 : ℕ) : ℤ) - 1) := eq_of_mul_inv_eq_one h
  rw [v_eq_one hodd, one_zpow, mul_one] at h2
  exact h2

private lemma rconj_u_af_of_odd {m n : ℕ} (hodd : Odd m) :
    rconj (u : SplitMetacyclicNuGroup m n) af = u := by
  have h := mk_rel (m := m) (n := n) 13
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_zpow, map_rconj] at h
  have h2 : rconj (u : SplitMetacyclicNuGroup m n) af =
      u * v ^ (((m - 1 : ℕ) : ℤ) - 1) := eq_of_mul_inv_eq_one h
  rw [v_eq_one hodd, one_zpow, mul_one] at h2
  exact h2

private lemma rcomm_a_b {m n : ℕ} :
    rcomm (a : SplitMetacyclicNuGroup m n) b = a ^ (((m - 1 : ℕ) : ℤ) - 1) := by
  have h := mk_rel (m := m) (n := n) 14
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_zpow, map_rcomm] at h
  exact eq_of_mul_inv_eq_one h

private lemma rconj_u_b_of_odd {m n : ℕ} (hodd : Odd m) :
    rconj (u : SplitMetacyclicNuGroup m n) b = u ^ (m - 1) := by
  have h := mk_rel (m := m) (n := n) 15
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow, map_zpow, map_rconj] at h
  have h2 : rconj (u : SplitMetacyclicNuGroup m n) b =
      u ^ (m - 1) * v ^ ((((m - 1 : ℕ) : ℤ) - 1) * (Nat.choose (m - 1) 2 : ℤ)) :=
    eq_of_mul_inv_eq_one h
  rw [v_eq_one hodd, one_zpow, mul_one] at h2
  exact h2

private lemma rconj_u_bf_of_odd {m n : ℕ} (hodd : Odd m) :
    rconj (u : SplitMetacyclicNuGroup m n) bf = u ^ (m - 1) := by
  have h := mk_rel (m := m) (n := n) 16
  dsimp only [splitMetacyclicNuRel] at h
  simp only [Matrix.cons_val, map_mul, map_inv, map_pow, map_zpow, map_rconj] at h
  have h2 : rconj (u : SplitMetacyclicNuGroup m n) bf =
      u ^ (m - 1) * v ^ ((((m - 1 : ℕ) : ℤ) - 1) * (Nat.choose (m - 1) 2 : ℤ)) :=
    eq_of_mul_inv_eq_one h
  rw [v_eq_one hodd, one_zpow, mul_one] at h2
  exact h2

private lemma u_pow_gcd {m n : ℕ} :
    (u : SplitMetacyclicNuGroup m n) ^
      Nat.gcd m (emFunc m ((m - 1 : ℕ) : ℤ) n).natAbs = 1 := by
  have h : (u : SplitMetacyclicNuGroup m n) ^
      Nat.gcd m (emFunc m ((m - 1 : ℕ) : ℤ) n).natAbs =
      PresentedGroup.mk _ (splitMetacyclicNuRel m n 17) := by
    dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 17)

private lemma commute_w {m n : ℕ} (g : SplitMetacyclicNuGroup m n) : Commute w g := by
  have hrel : ∀ (i : Fin 42) (d : SplitMetacyclicNuGroup m n),
      rcomm w d = PresentedGroup.mk _ (splitMetacyclicNuRel m n i) → rcomm w d = 1 :=
    fun i _ h ↦ h.trans (mk_rel i)
  refine PresentedGroup.induction_on
    (C := fun g : SplitMetacyclicNuGroup m n ↦ Commute w g) g fun word ↦ ?_
  induction word using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_right w
  | of i =>
    fin_cases i
    · exact rcomm_eq_one_iff_commute.mp (hrel 26 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 27 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 28 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 29 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 30 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 31 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 32 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
    · exact rcomm_eq_one_iff_commute.mp (hrel 33 _
        (by dsimp only [splitMetacyclicNuRel]; simp only [Matrix.cons_val, map_rcomm]; rfl))
  | inv_of _ ih => rw [map_inv]; exact ih.inv_right
  | mul _ _ ihx ihy => rw [map_mul]; exact ihx.mul_right ihy

end SplitMetacyclicNuGroup

private lemma splitMetacyclicNuToThmA_rels {m n : ℕ} (hodd : Odd m) (i : Fin 42) :
    FreeGroup.lift
      ![(MetacyclicThmAGroup.x₁ : MetacyclicThmAGroup m n (m - 1) 0),
        MetacyclicThmAGroup.y₁, MetacyclicThmAGroup.x₂, MetacyclicThmAGroup.y₂,
        MetacyclicThmAGroup.u, MetacyclicThmAGroup.v, MetacyclicThmAGroup.w,
        MetacyclicThmAGroup.z]
      (splitMetacyclicNuRel m n i) = 1 := by
  let r : ℕ := m - 1
  let M := MetacyclicThmAGroup m n r 0
  let vals : Fin 8 → M :=
    ![MetacyclicThmAGroup.x₁, MetacyclicThmAGroup.y₁, MetacyclicThmAGroup.x₂,
      MetacyclicThmAGroup.y₂, MetacyclicThmAGroup.u, MetacyclicThmAGroup.v,
      MetacyclicThmAGroup.w, MetacyclicThmAGroup.z]
  have h0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 8)) = MetacyclicThmAGroup.x₁ := by
    simp [vals]
  have h1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 8)) = MetacyclicThmAGroup.y₁ := by
    simp [vals]
  have h2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 8)) = MetacyclicThmAGroup.x₂ := by
    simp [vals]
  have h3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 8)) = MetacyclicThmAGroup.y₂ := by
    simp [vals]
  have h4 : FreeGroup.lift vals (FreeGroup.of (4 : Fin 8)) = MetacyclicThmAGroup.u := by
    simp [vals]
  have h5 : FreeGroup.lift vals (FreeGroup.of (5 : Fin 8)) = MetacyclicThmAGroup.v := by
    simp [vals]
  have h6 : FreeGroup.lift vals (FreeGroup.of (6 : Fin 8)) = MetacyclicThmAGroup.w := by
    simp [vals]
  have h7 : FreeGroup.lift vals (FreeGroup.of (7 : Fin 8)) = MetacyclicThmAGroup.z := by
    simp [vals]
  have hv1 : (MetacyclicThmAGroup.v : M) = 1 := by
    have hv := MetacyclicThmAGroup.v_pow_gcd (m := m) (n := n) (r := r) (s := 0)
    rwa [odd_gcd_sub_one_sub_one hodd, pow_one] at hv
  have hz1 : (MetacyclicThmAGroup.z : M) = 1 := by
    have hz := MetacyclicThmAGroup.z_pow_gcd (m := m) (n := n) (r := r) (s := 0)
    dsimp only at hz
    rw [odd_gcd_sub_one_sub_one hodd, Nat.gcd_one_left, pow_one] at hz
    exact hz
  have hob : metacyclicOrderB m n 0 = n := by
    rw [metacyclicOrderB_def, Nat.gcd_zero_right, Nat.div_self hodd.pos, mul_one]
  fin_cases i
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 8) ^ m) = 1
    rw [map_pow, h0]; exact MetacyclicThmAGroup.x₁_pow_m
  · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 8) ^ m) = 1
    rw [map_pow, h2]; exact MetacyclicThmAGroup.x₂_pow_m
  · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 8) ^ n) = 1
    rw [map_pow, h1, MetacyclicThmAGroup.y₁_pow_n, pow_zero]
  · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 8) ^ n) = 1
    rw [map_pow, h3, MetacyclicThmAGroup.y₂_pow_n, pow_zero]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (2 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (2 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_rcomm, h2, h3, MetacyclicThmAGroup.rcomm_x₂_y₂,
      mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (6 : Fin 8) ^ n) = 1
    rw [map_pow, h6, ← MetacyclicThmAGroup.u_pow_s_eq_w_pow_n, pow_zero]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, h0, h3, h4, MetacyclicThmAGroup.rcomm_x₁_y₂, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (5 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, h0, h2, h5, MetacyclicThmAGroup.rcomm_x₁_x₂, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (6 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, h1, h3, h6, MetacyclicThmAGroup.rcomm_y₁_y₂, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      ((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_inv, map_rcomm, h1, h2, h4, h7,
      MetacyclicThmAGroup.rcomm_y₁_x₂, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ _) = 1
    rw [map_pow, h5, hv1, one_pow]
  · change FreeGroup.lift vals (FreeGroup.of (7 : Fin 8) ^ _) = 1
    rw [map_pow, h7, hz1, one_pow]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (0 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) * FreeGroup.of (5 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_zpow, map_rconj, h4, h0, h5, hv1, one_zpow, mul_one,
      MetacyclicThmAGroup.rconj_u_x₁, mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) * FreeGroup.of (5 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_zpow, map_rconj, h4, h2, h5, hv1, one_zpow, mul_one,
      MetacyclicThmAGroup.rconj_u_x₂, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (0 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_rcomm, h0, h1, MetacyclicThmAGroup.rcomm_x₁_y₁,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r *
        FreeGroup.of (5 : Fin 8) ^ (((r : ℤ) - 1) * (Nat.choose r 2 : ℤ)))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_pow, map_zpow, map_rconj, h4, h1, h5, hv1, one_zpow,
      mul_one, MetacyclicThmAGroup.rconj_u_y₁, mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r *
        FreeGroup.of (5 : Fin 8) ^ (((r : ℤ) - 1) * (Nat.choose r 2 : ℤ)))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_pow, map_zpow, map_rconj, h4, h3, h5, hv1, one_zpow,
      mul_one, MetacyclicThmAGroup.rconj_u_y₂, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ _) = 1
    rw [map_pow, h4]
    have hu := MetacyclicThmAGroup.u_pow_gcd (m := m) (n := n) (r := r) (s := 0)
    simpa [hob] using hu
  all_goals
    change FreeGroup.lift vals (rcomm _ _) = 1
    rw [map_rcomm]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, rcomm_eq_one_iff_commute]
    first
    | exact (MetacyclicThmAGroup.commute_vwz _).1
    | exact (MetacyclicThmAGroup.commute_vwz _).2.1
    | exact (MetacyclicThmAGroup.commute_vwz _).2.2

private def splitMetacyclicNuToThmA {m n : ℕ} (hodd : Odd m) :
    SplitMetacyclicNuGroup m n →* MetacyclicThmAGroup m n (m - 1) 0 :=
  SplitMetacyclicNuGroup.lift
    MetacyclicThmAGroup.x₁ MetacyclicThmAGroup.y₁ MetacyclicThmAGroup.x₂ MetacyclicThmAGroup.y₂
    MetacyclicThmAGroup.u MetacyclicThmAGroup.v MetacyclicThmAGroup.w MetacyclicThmAGroup.z
    (splitMetacyclicNuToThmA_rels hodd)

private lemma thmAToSplitMetacyclicNu_rels {m n : ℕ} (hodd : Odd m) (i : Fin 46) :
    FreeGroup.lift
      ![(SplitMetacyclicNuGroup.a : SplitMetacyclicNuGroup m n),
        SplitMetacyclicNuGroup.b, SplitMetacyclicNuGroup.af, SplitMetacyclicNuGroup.bf,
        SplitMetacyclicNuGroup.u, SplitMetacyclicNuGroup.v, SplitMetacyclicNuGroup.w,
        SplitMetacyclicNuGroup.z]
      (metacyclicThmARel m n (m - 1) 0 i) = 1 := by
  let r : ℕ := m - 1
  let S := SplitMetacyclicNuGroup m n
  let vals : Fin 8 → S :=
    ![SplitMetacyclicNuGroup.a, SplitMetacyclicNuGroup.b, SplitMetacyclicNuGroup.af,
      SplitMetacyclicNuGroup.bf, SplitMetacyclicNuGroup.u, SplitMetacyclicNuGroup.v,
      SplitMetacyclicNuGroup.w, SplitMetacyclicNuGroup.z]
  have h0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 8)) = SplitMetacyclicNuGroup.a := by
    simp [vals]
  have h1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 8)) = SplitMetacyclicNuGroup.b := by
    simp [vals]
  have h2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 8)) = SplitMetacyclicNuGroup.af := by
    simp [vals]
  have h3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 8)) = SplitMetacyclicNuGroup.bf := by
    simp [vals]
  have h4 : FreeGroup.lift vals (FreeGroup.of (4 : Fin 8)) = SplitMetacyclicNuGroup.u := by
    simp [vals]
  have h5 : FreeGroup.lift vals (FreeGroup.of (5 : Fin 8)) = SplitMetacyclicNuGroup.v := by
    simp [vals]
  have h6 : FreeGroup.lift vals (FreeGroup.of (6 : Fin 8)) = SplitMetacyclicNuGroup.w := by
    simp [vals]
  have h7 : FreeGroup.lift vals (FreeGroup.of (7 : Fin 8)) = SplitMetacyclicNuGroup.z := by
    simp [vals]
  have hv1 : (SplitMetacyclicNuGroup.v : S) = 1 := SplitMetacyclicNuGroup.v_eq_one hodd
  have hz1 : (SplitMetacyclicNuGroup.z : S) = 1 := SplitMetacyclicNuGroup.z_eq_one hodd
  have hob : metacyclicOrderB m n 0 = n := by
    rw [metacyclicOrderB_def, Nat.gcd_zero_right, Nat.div_self hodd.pos, mul_one]
  have hu_em : (SplitMetacyclicNuGroup.u : S) ^ emFunc m ((r : ℕ) : ℤ) n = 1 := by
    have hdvd : orderOf (SplitMetacyclicNuGroup.u : S) ∣ (emFunc m ((r : ℕ) : ℤ) n).natAbs :=
      (orderOf_dvd_of_pow_eq_one SplitMetacyclicNuGroup.u_pow_gcd).trans (Nat.gcd_dvd_right _ _)
    have hnat : (SplitMetacyclicNuGroup.u : S) ^ (emFunc m ((r : ℕ) : ℤ) n).natAbs = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd
    cases hq : emFunc m ((r : ℕ) : ℤ) n with
    | ofNat k => simpa [hq] using hnat
    | negSucc k =>
      rw [zpow_negSucc, inv_eq_one]
      simpa [hq] using hnat
  fin_cases i
  · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 8) ^ m) = 1
    rw [map_pow, h0]; exact SplitMetacyclicNuGroup.a_pow_m
  · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 8) ^ m) = 1
    rw [map_pow, h2]; exact SplitMetacyclicNuGroup.af_pow_m
  · change FreeGroup.lift vals (FreeGroup.of (1 : Fin 8) ^ n * (FreeGroup.of (0 : Fin 8) ^ 0)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, pow_zero, map_one, inv_one, mul_one, h1]
    exact SplitMetacyclicNuGroup.b_pow_n
  · change FreeGroup.lift vals (FreeGroup.of (3 : Fin 8) ^ n * (FreeGroup.of (2 : Fin 8) ^ 0)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, pow_zero, map_one, inv_one, mul_one, h3]
    exact SplitMetacyclicNuGroup.bf_pow_n
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (0 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_rcomm, h0, h1, SplitMetacyclicNuGroup.rcomm_a_b,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (2 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (2 : Fin 8) ^ ((r : ℤ) - 1))⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_rcomm, h2, h3, SplitMetacyclicNuGroup.rcomm_af_bf,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, h0, h3, h4, SplitMetacyclicNuGroup.rcomm_a_bf, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (0 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (5 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, h0, h2, h5, SplitMetacyclicNuGroup.rcomm_a_af, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (6 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rcomm, h1, h3, h6, SplitMetacyclicNuGroup.rcomm_b_bf, mul_inv_cancel]
  · change FreeGroup.lift vals (rcomm (FreeGroup.of (1 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      ((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_inv, map_rcomm, h1, h2, h4, h7,
      SplitMetacyclicNuGroup.rcomm_b_af, mul_inv_cancel]
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ _) = 1
    rw [map_pow, h5, hv1, one_pow]
  · change FreeGroup.lift vals (FreeGroup.of (6 : Fin 8) ^ _) = 1
    rw [map_pow, h6, pow_mul, SplitMetacyclicNuGroup.w_pow_n, one_pow]
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ 0 *
      (FreeGroup.of (6 : Fin 8) ^ n)⁻¹) = 1
    rw [map_mul, map_inv, pow_zero, map_one, one_mul, inv_eq_one, map_pow, h6]
    exact SplitMetacyclicNuGroup.w_pow_n
  · change FreeGroup.lift vals (((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8)) ^ 0 *
      (FreeGroup.of (6 : Fin 8) ^ n)⁻¹) = 1
    rw [map_mul, map_inv, pow_zero, map_one, one_mul, inv_eq_one, map_pow, h6]
    exact SplitMetacyclicNuGroup.w_pow_n
  · change FreeGroup.lift vals (FreeGroup.of (5 : Fin 8) ^ 0 *
      (FreeGroup.of (4 : Fin 8) ^ emFunc m r n)⁻¹) = 1
    rw [map_mul, map_inv, pow_zero, map_one, one_mul, inv_eq_one, map_zpow, h4]
    exact hu_em
  · change FreeGroup.lift vals (((FreeGroup.of (4 : Fin 8))⁻¹ * FreeGroup.of (7 : Fin 8)) ^
      emFunc m r n * (FreeGroup.of (4 : Fin 8) ^ emFunc m r n)⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow, h4, h7, hz1, mul_one, inv_zpow,
      hu_em, inv_one, mul_one]
  · change FreeGroup.lift vals (FreeGroup.of (4 : Fin 8) ^ _) = 1
    rw [map_pow, h4]
    simpa [hob] using (SplitMetacyclicNuGroup.u_pow_gcd (m := m) (n := n))
  · change FreeGroup.lift vals (FreeGroup.of (7 : Fin 8) ^ _) = 1
    rw [map_pow, h7, hz1, one_pow]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (0 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rconj, h4, h0, SplitMetacyclicNuGroup.rconj_u_a_of_odd hodd,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (2 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8))⁻¹) = 1
    rw [map_mul, map_inv, map_rconj, h4, h2, SplitMetacyclicNuGroup.rconj_u_af_of_odd hodd,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (1 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_rconj, h4, h1, SplitMetacyclicNuGroup.rconj_u_b_of_odd hodd,
      mul_inv_cancel]
  · change FreeGroup.lift vals (rconj (FreeGroup.of (4 : Fin 8)) (FreeGroup.of (3 : Fin 8)) *
      (FreeGroup.of (4 : Fin 8) ^ r)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_rconj, h4, h3,
      SplitMetacyclicNuGroup.rconj_u_bf_of_odd hodd, mul_inv_cancel]
  all_goals
    change FreeGroup.lift vals (rcomm _ _) = 1
    rw [map_rcomm]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, hv1, hz1, rcomm_eq_one_iff_commute]
    first
    | exact Commute.one_left _
    | exact SplitMetacyclicNuGroup.commute_w _

private def thmAToSplitMetacyclicNu {m n : ℕ} (hodd : Odd m) :
    MetacyclicThmAGroup m n (m - 1) 0 →* SplitMetacyclicNuGroup m n :=
  MetacyclicThmAGroup.lift
    SplitMetacyclicNuGroup.a SplitMetacyclicNuGroup.b SplitMetacyclicNuGroup.af
    SplitMetacyclicNuGroup.bf SplitMetacyclicNuGroup.u SplitMetacyclicNuGroup.v
    SplitMetacyclicNuGroup.w SplitMetacyclicNuGroup.z
    (thmAToSplitMetacyclicNu_rels hodd)

/-- For a finite split metacyclic group $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and
$(m - 1)^n \equiv 1 \pmod m$, the 8-generator presented group `SplitMetacyclicNuGroup m n` is
canonically isomorphic to `NuGroup G`. -/
def splitMetacyclicNuMulEquivNu {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    SplitMetacyclicNuGroup m n ≃* NuGroup (MetacyclicGroup m n (m - 1) 0) :=
  let φ := splitMetacyclicNuToThmA (n := n) hodd
  let ψ := thmAToSplitMetacyclicNu (n := n) hodd
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    refine SplitMetacyclicNuGroup.hom_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [φ, ψ, splitMetacyclicNuToThmA, thmAToSplitMetacyclicNu]
  have hright : φ.comp ψ = MonoidHom.id _ := by
    refine MetacyclicThmAGroup.hom_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [φ, ψ, splitMetacyclicNuToThmA, thmAToSplitMetacyclicNu]
  ({ toFun := φ
     invFun := ψ
     map_mul' := map_mul φ
     left_inv := DFunLike.congr_fun hleft
     right_inv := DFunLike.congr_fun hright } :
    SplitMetacyclicNuGroup m n ≃* MetacyclicThmAGroup m n (m - 1) 0).trans
    (metacyclicThmAMulEquivNu hodd hn hrn (by simp))

/-! ### 3. Split 4-Generator Presentation of $G \otimes G$ for $G = g(a, b; m, n, m - 1, 0)$ -/

/-- Indexed list of the 10 defining relators on 4 generators
$0 \mapsto u, 1 \mapsto v, 2 \mapsto w, 3 \mapsto z$
for $G \otimes G$ on $G = g(a, b; m, n, m - 1, 0)$. -/
@[expose] def splitMetacyclicTensorRel (m n : ℕ) : Fin 10 → FreeGroup (Fin 4) :=
  let u : FreeGroup (Fin 4) := FreeGroup.of 0
  let v : FreeGroup (Fin 4) := FreeGroup.of 1
  let w : FreeGroup (Fin 4) := FreeGroup.of 2
  let z : FreeGroup (Fin 4) := FreeGroup.of 3
  ![w ^ n,
    u ^ m,
    rcomm u v,
    rcomm v w,
    rcomm v z,
    rcomm w z,
    v,
    z,
    rcomm u w,
    rcomm u z]

/-- Relator set `Set.range (splitMetacyclicTensorRel m n)` for the 4-generator presentation of
$G \otimes G$ on $G = g(a, b; m, n, m - 1, 0)$. -/
def splitMetacyclicTensorRelSet (m n : ℕ) : Set (FreeGroup (Fin 4)) :=
  Set.range (splitMetacyclicTensorRel m n)

/-- The 4-generator presented abelian group $\langle u, v, w, z \mid w^n = 1, u^m = 1, v = 1,
z = 1, \dots \rangle$ for $G \otimes G$ on $G = g(a, b; m, n, m - 1, 0)$. -/
def SplitMetacyclicTensorGroup (m n : ℕ) : Type :=
  PresentedGroup (splitMetacyclicTensorRelSet m n)
deriving Group, Inhabited

namespace SplitMetacyclicTensorGroup

/-- Generator $u$ of `SplitMetacyclicTensorGroup m n`. -/
def u {m n : ℕ} : SplitMetacyclicTensorGroup m n := PresentedGroup.of (0 : Fin 4)
/-- Generator $v$ of `SplitMetacyclicTensorGroup m n`. -/
def v {m n : ℕ} : SplitMetacyclicTensorGroup m n := PresentedGroup.of (1 : Fin 4)
/-- Generator $w$ of `SplitMetacyclicTensorGroup m n`. -/
def w {m n : ℕ} : SplitMetacyclicTensorGroup m n := PresentedGroup.of (2 : Fin 4)
/-- Generator $z$ of `SplitMetacyclicTensorGroup m n`. -/
def z {m n : ℕ} : SplitMetacyclicTensorGroup m n := PresentedGroup.of (3 : Fin 4)

private lemma mk_rel {m n : ℕ} (i : Fin 10) :
    (PresentedGroup.mk (splitMetacyclicTensorRelSet m n) (splitMetacyclicTensorRel m n i) :
      SplitMetacyclicTensorGroup m n) = 1 :=
  PresentedGroup.one_of_mem ⟨i, rfl⟩

/-- Universal property of `SplitMetacyclicTensorGroup m n` on the 4 generators $(u, v, w, z)$. -/
def lift {m n : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H)
    (hrels : ∀ i : Fin 10,
      FreeGroup.lift ![vu, vv, vw, vz] (splitMetacyclicTensorRel m n i) = 1) :
    SplitMetacyclicTensorGroup m n →* H :=
  PresentedGroup.toGroup (f := ![vu, vv, vw, vz]) <| by
    rintro _ ⟨i, rfl⟩; exact hrels i

@[simp] theorem lift_u {m n : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) vu vv vw vz hrels u = vu :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_v {m n : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) vu vv vw vz hrels v = vv :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_w {m n : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) vu vv vw vz hrels w = vw :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_z {m n : ℕ} {H : Type*} [Group H]
    (vu vv vw vz : H) (hrels) :
    lift (m := m) (n := n) vu vv vw vz hrels z = vz :=
  PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `SplitMetacyclicTensorGroup m n`. -/
@[ext]
theorem hom_ext {m n : ℕ} {H : Type*} [Group H]
    {f g : SplitMetacyclicTensorGroup m n →* H}
    (hu : f u = g u) (hv : f v = g v) (hw : f w = g w) (hz : f z = g z) :
    f = g := by
  refine PresentedGroup.ext fun i ↦ ?_
  fin_cases i <;> assumption

private lemma w_pow_n {m n : ℕ} : (w : SplitMetacyclicTensorGroup m n) ^ n = 1 := by
  have h : (w : SplitMetacyclicTensorGroup m n) ^ n =
      PresentedGroup.mk _ (splitMetacyclicTensorRel m n 0) := by
    dsimp only [splitMetacyclicTensorRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 0)

private lemma u_pow_m {m n : ℕ} : (u : SplitMetacyclicTensorGroup m n) ^ m = 1 := by
  have h : (u : SplitMetacyclicTensorGroup m n) ^ m =
      PresentedGroup.mk _ (splitMetacyclicTensorRel m n 1) := by
    dsimp only [splitMetacyclicTensorRel]; simp only [Matrix.cons_val, map_pow]; rfl
  exact h.trans (mk_rel 1)

private lemma v_eq_one {m n : ℕ} : (v : SplitMetacyclicTensorGroup m n) = 1 :=
  mk_rel 6

private lemma z_eq_one {m n : ℕ} : (z : SplitMetacyclicTensorGroup m n) = 1 :=
  mk_rel 7

private lemma commute_u_w {m n : ℕ} :
    Commute (u : SplitMetacyclicTensorGroup m n) w := by
  refine rcomm_eq_one_iff_commute.mp ?_
  have h : rcomm (u : SplitMetacyclicTensorGroup m n) w =
      PresentedGroup.mk _ (splitMetacyclicTensorRel m n 8) := by
    dsimp only [splitMetacyclicTensorRel]; simp only [Matrix.cons_val, map_rcomm]; rfl
  exact h.trans (mk_rel 8)

end SplitMetacyclicTensorGroup

private def zmodHomOfPowEqOne {N : ℕ} {H : Type*} [Group H] (g : H) (hg : g ^ N = 1) :
    Multiplicative (ZMod N) →* H :=
  (ZMod.lift N ⟨zmultiplesHom (Additive H) (Additive.ofMul g), by
    simpa using congrArg Additive.ofMul hg⟩).toMultiplicativeLeft

private lemma zmodHomOfPowEqOne_ofAdd_one {N : ℕ} {H : Type*} [Group H] (g : H)
    (hg : g ^ N = 1) :
    zmodHomOfPowEqOne g hg (Multiplicative.ofAdd 1) = g := by
  let p : {f : ℤ →+ Additive H // f (N : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive H) (Additive.ofMul g), by simpa using congrArg Additive.ofMul hg⟩
  have h := congrArg Additive.toMul (ZMod.lift_coe N p 1)
  simpa [zmodHomOfPowEqOne, p] using h

private lemma zmodHom_ext {N : ℕ} {H : Type*} [Group H]
    {f g : Multiplicative (ZMod N) →* H}
    (h1 : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) :
    f = g := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hx : x = (Multiplicative.ofAdd (1 : ZMod N)) ^ z := by
    apply Multiplicative.toAdd.injective
    rw [← hz]
    change _ = z • (1 : ZMod N)
    rw [zsmul_one]
  rw [hx, map_zpow, map_zpow, h1]

private lemma rcomm_eq_one_of_comm_prod {H : Type*} [CommGroup H] (a b : H) : rcomm a b = 1 := by
  rw [rcomm_def, mul_comm a⁻¹ b⁻¹, mul_assoc b⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]

/-- Canonical isomorphism identifying `SplitMetacyclicTensorGroup m n` with
`Multiplicative (ZMod m) × Multiplicative (ZMod n)` for all $m, n \in \mathbb{N}$. -/
def splitMetacyclicTensorMulEquivProd (m n : ℕ) :
    SplitMetacyclicTensorGroup m n ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) := by
  let P := Multiplicative (ZMod m) × Multiplicative (ZMod n)
  let vu : P := (Multiplicative.ofAdd 1, 1)
  let vw : P := (1, Multiplicative.ofAdd 1)
  let vals : Fin 4 → P := ![vu, 1, vw, 1]
  have h0 : FreeGroup.lift vals (FreeGroup.of (0 : Fin 4)) = vu := by simp [vals]
  have h1 : FreeGroup.lift vals (FreeGroup.of (1 : Fin 4)) = 1 := by simp [vals]
  have h2 : FreeGroup.lift vals (FreeGroup.of (2 : Fin 4)) = vw := by simp [vals]
  have h3 : FreeGroup.lift vals (FreeGroup.of (3 : Fin 4)) = 1 := by simp [vals]
  let φ : SplitMetacyclicTensorGroup m n →* P :=
    SplitMetacyclicTensorGroup.lift vu 1 vw 1 fun i ↦ by
      fin_cases i
      · change FreeGroup.lift vals (FreeGroup.of (2 : Fin 4) ^ n) = 1
        rw [map_pow, h2]
        dsimp only [vw]
        rw [Prod.pow_mk, one_pow]
        ext
        · rfl
        · change Multiplicative.ofAdd (n • (1 : ZMod n)) = Multiplicative.ofAdd 0
          rw [nsmul_one, ZMod.natCast_self]
      · change FreeGroup.lift vals (FreeGroup.of (0 : Fin 4) ^ m) = 1
        rw [map_pow, h0]
        dsimp only [vu]
        rw [Prod.pow_mk, one_pow]
        ext
        · change Multiplicative.ofAdd (m • (1 : ZMod m)) = Multiplicative.ofAdd 0
          rw [nsmul_one, ZMod.natCast_self]
        · rfl
      · change FreeGroup.lift vals (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift vals (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift vals (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift vals (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · exact h1
      · exact h3
      · change FreeGroup.lift vals (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift vals (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
  let fu := zmodHomOfPowEqOne (SplitMetacyclicTensorGroup.u (m := m) (n := n))
    SplitMetacyclicTensorGroup.u_pow_m
  let fw := zmodHomOfPowEqOne (SplitMetacyclicTensorGroup.w (m := m) (n := n))
    SplitMetacyclicTensorGroup.w_pow_n
  have hcomm_fu_fw : ∀ x y, Commute (fu x) (fw y) := fun x y ↦ by
    obtain ⟨zx, hzx⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    obtain ⟨zy, hzy⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    have hx : x = (Multiplicative.ofAdd (1 : ZMod m)) ^ zx :=
      Multiplicative.toAdd.injective (by rw [← hzx]; change _ = zx • (1 : ZMod m); rw [zsmul_one])
    have hy : y = (Multiplicative.ofAdd (1 : ZMod n)) ^ zy :=
      Multiplicative.toAdd.injective (by rw [← hzy]; change _ = zy • (1 : ZMod n); rw [zsmul_one])
    rw [hx, hy, map_zpow, map_zpow, zmodHomOfPowEqOne_ofAdd_one, zmodHomOfPowEqOne_ofAdd_one]
    exact (SplitMetacyclicTensorGroup.commute_u_w.zpow_left zx).zpow_right zy
  let ψ : P →* SplitMetacyclicTensorGroup m n :=
    { toFun := fun p ↦ fu p.1 * fw p.2
      map_one' := by change fu 1 * fw 1 = 1; simp
      map_mul' := fun p q ↦ by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
        calc fu p.1 * fu q.1 * (fw p.2 * fw q.2)
            = fu p.1 * (fu q.1 * fw p.2) * fw q.2 := by group
          _ = fu p.1 * (fw p.2 * fu q.1) * fw q.2 := by rw [(hcomm_fu_fw q.1 p.2).eq]
          _ = fu p.1 * fw p.2 * (fu q.1 * fw q.2) := by group }
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    refine SplitMetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_
    · dsimp only [φ, ψ, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [SplitMetacyclicTensorGroup.lift_u]
      change fu (Multiplicative.ofAdd 1) * fw (1 : Multiplicative (ZMod n)) =
        SplitMetacyclicTensorGroup.u
      rw [fw.map_one, mul_one, zmodHomOfPowEqOne_ofAdd_one]
    · dsimp only [φ, ψ, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [SplitMetacyclicTensorGroup.lift_v, map_one, SplitMetacyclicTensorGroup.v_eq_one]
    · dsimp only [φ, ψ, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [SplitMetacyclicTensorGroup.lift_w]
      change fu (1 : Multiplicative (ZMod m)) * fw (Multiplicative.ofAdd 1) =
        SplitMetacyclicTensorGroup.w
      rw [fu.map_one, one_mul, zmodHomOfPowEqOne_ofAdd_one]
    · dsimp only [φ, ψ, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [SplitMetacyclicTensorGroup.lift_z, map_one, SplitMetacyclicTensorGroup.z_eq_one]
  have hright : φ.comp ψ = MonoidHom.id _ := by
    have hinl : (φ.comp ψ).comp (MonoidHom.inl _ _) = MonoidHom.inl _ _ :=
      zmodHom_ext (by
        change φ (fu (Multiplicative.ofAdd (1 : ZMod m)) * fw (1 : Multiplicative (ZMod n))) = vu
        rw [fw.map_one, mul_one]
        dsimp only [fu]
        rw [zmodHomOfPowEqOne_ofAdd_one]
        exact SplitMetacyclicTensorGroup.lift_u ..)
    have hinr : (φ.comp ψ).comp (MonoidHom.inr _ _) = MonoidHom.inr _ _ :=
      zmodHom_ext (by
        change φ (fu (1 : Multiplicative (ZMod m)) * fw (Multiplicative.ofAdd (1 : ZMod n))) = vw
        rw [fu.map_one, one_mul]
        dsimp only [fw]
        rw [zmodHomOfPowEqOne_ofAdd_one]
        exact SplitMetacyclicTensorGroup.lift_w ..)
    ext p : 1
    have hp : p = (p.1, 1) * (1, p.2) := Prod.ext (mul_one p.1).symm (one_mul p.2).symm
    rw [hp, map_mul, MonoidHom.id_apply]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hinl p.1) (DFunLike.congr_fun hinr p.2)
  exact
    { toFun := φ
      invFun := ψ
      map_mul' := map_mul φ
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright }

private def splitMetacyclicTensorMulEquivThmATensor {m n : ℕ} (hodd : Odd m)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    SplitMetacyclicTensorGroup m n ≃* MetacyclicTensorGroup m n (m - 1) 0 := by
  let r : ℕ := m - 1
  let A := MetacyclicTensorGroup m n r 0
  let S := SplitMetacyclicTensorGroup m n
  have hvA : (MetacyclicTensorGroup.v : A) = 1 := by
    have hv := MetacyclicTensorGroup.v_pow_gcd (m := m) (n := n) (r := r) (s := 0)
    rwa [odd_gcd_sub_one_sub_one hodd, pow_one] at hv
  have hzA : (MetacyclicTensorGroup.z : A) = 1 := by
    have hz := MetacyclicTensorGroup.z_pow_gcd (m := m) (n := n) (r := r) (s := 0)
    dsimp only at hz
    rw [odd_gcd_sub_one_sub_one hodd, Nat.gcd_one_left, pow_one] at hz
    exact hz
  let valsF : Fin 4 → A := ![MetacyclicTensorGroup.u, 1, MetacyclicTensorGroup.w, 1]
  have hf0 : FreeGroup.lift valsF (FreeGroup.of (0 : Fin 4)) = MetacyclicTensorGroup.u := by
    simp [valsF]
  have hf1 : FreeGroup.lift valsF (FreeGroup.of (1 : Fin 4)) = 1 := by simp [valsF]
  have hf2 : FreeGroup.lift valsF (FreeGroup.of (2 : Fin 4)) = MetacyclicTensorGroup.w := by
    simp [valsF]
  have hf3 : FreeGroup.lift valsF (FreeGroup.of (3 : Fin 4)) = 1 := by simp [valsF]
  let φ : S →* A := SplitMetacyclicTensorGroup.lift
    MetacyclicTensorGroup.u 1 MetacyclicTensorGroup.w 1 fun i ↦ by
      fin_cases i
      · change FreeGroup.lift valsF (FreeGroup.of (2 : Fin 4) ^ n) = 1
        rw [map_pow, hf2, ← MetacyclicTensorGroup.u_pow_s_eq_w_pow_n, pow_zero]
      · change FreeGroup.lift valsF (FreeGroup.of (0 : Fin 4) ^ m) = 1
        rw [map_pow, hf0]; exact MetacyclicTensorGroup.u_pow_m
      · change FreeGroup.lift valsF (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift valsF (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift valsF (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift valsF (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · exact hf1
      · exact hf3
      · change FreeGroup.lift valsF (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
      · change FreeGroup.lift valsF (rcomm _ _) = 1
        rw [map_rcomm]; exact rcomm_eq_one_of_comm_prod _ _
  let valsB : Fin 4 → S := ![SplitMetacyclicTensorGroup.u, 1, SplitMetacyclicTensorGroup.w, 1]
  have hb0 : FreeGroup.lift valsB (FreeGroup.of (0 : Fin 4)) = SplitMetacyclicTensorGroup.u := by
    simp [valsB]
  have hb1 : FreeGroup.lift valsB (FreeGroup.of (1 : Fin 4)) = 1 := by simp [valsB]
  have hb2 : FreeGroup.lift valsB (FreeGroup.of (2 : Fin 4)) = SplitMetacyclicTensorGroup.w := by
    simp [valsB]
  have hb3 : FreeGroup.lift valsB (FreeGroup.of (3 : Fin 4)) = 1 := by simp [valsB]
  have hob : metacyclicOrderB m n 0 = n := by
    rw [metacyclicOrderB_def, Nat.gcd_zero_right, Nat.div_self hodd.pos, mul_one]
  have huS_em : (SplitMetacyclicTensorGroup.u : S) ^ emFunc m ((r : ℕ) : ℤ) n = 1 := by
    obtain ⟨q, hq⟩ := dvd_emFunc_sub_one_of_odd hodd hrn
    rw [hq, zpow_mul, zpow_natCast, SplitMetacyclicTensorGroup.u_pow_m, one_zpow]
  let ψ : A →* S := MetacyclicTensorGroup.lift
    SplitMetacyclicTensorGroup.u 1 SplitMetacyclicTensorGroup.w 1 fun i ↦ by
      fin_cases i
      · change FreeGroup.lift valsB (FreeGroup.of (0 : Fin 4) ^ _) = 1
        rw [map_pow, hb0]
        have hexp : Nat.gcd m (Nat.gcd (emFunc m r (metacyclicOrderB m n 0)).natAbs
            (0 * metacyclicK m n r 0)) = m := by
          rw [hob, zero_mul, Nat.gcd_zero_right]; exact gcd_emFunc_sub_one_eq_self hodd hrn
        rw [hexp]; exact SplitMetacyclicTensorGroup.u_pow_m
      · change FreeGroup.lift valsB (FreeGroup.of (1 : Fin 4) ^ _) = 1
        rw [map_pow, hb1, one_pow]
      · change FreeGroup.lift valsB (FreeGroup.of (3 : Fin 4) ^ _) = 1
        rw [map_pow, hb3, one_pow]
      · change FreeGroup.lift valsB (FreeGroup.of (2 : Fin 4) ^ _) = 1
        rw [map_pow, hb2, pow_mul, SplitMetacyclicTensorGroup.w_pow_n, one_pow]
      · change FreeGroup.lift valsB (FreeGroup.of (0 : Fin 4) ^ 0 *
          (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
        rw [map_mul, map_inv, pow_zero, map_one, one_mul, inv_eq_one, map_pow, hb2]
        exact SplitMetacyclicTensorGroup.w_pow_n
      · change FreeGroup.lift valsB (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^ 0 *
          (FreeGroup.of (2 : Fin 4) ^ n)⁻¹) = 1
        rw [map_mul, map_inv, pow_zero, map_one, one_mul, inv_eq_one, map_pow, hb2]
        exact SplitMetacyclicTensorGroup.w_pow_n
      · change FreeGroup.lift valsB (FreeGroup.of (0 : Fin 4) ^ emFunc m r n *
          (FreeGroup.of (1 : Fin 4) ^ 0)⁻¹) = 1
        rw [map_mul, map_inv, pow_zero, map_one, inv_one, mul_one, map_zpow, hb0]
        exact huS_em
      · change FreeGroup.lift valsB (((FreeGroup.of (0 : Fin 4))⁻¹ * FreeGroup.of (3 : Fin 4)) ^
          emFunc m r n * (FreeGroup.of (1 : Fin 4) ^ 0)⁻¹) = 1
        rw [map_mul, map_inv, pow_zero, map_one, inv_one, mul_one, map_zpow, map_mul, map_inv,
          hb0, hb3, mul_one, inv_zpow, huS_em, inv_one]
      all_goals
        change FreeGroup.lift valsB (rcomm _ _) = 1
        rw [map_rcomm]
        simp only [hb0, hb1, hb2, hb3, rcomm_eq_one_iff_commute]
        first | exact Commute.one_left _ | exact Commute.one_right _ |
          exact SplitMetacyclicTensorGroup.commute_u_w
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    refine SplitMetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_ <;>
      dsimp only [φ, ψ, MonoidHom.comp_apply, MonoidHom.id_apply]
    · rw [SplitMetacyclicTensorGroup.lift_u, MetacyclicTensorGroup.lift_u]; rfl
    · rw [SplitMetacyclicTensorGroup.lift_v, map_one, SplitMetacyclicTensorGroup.v_eq_one]; rfl
    · rw [SplitMetacyclicTensorGroup.lift_w, MetacyclicTensorGroup.lift_w]; rfl
    · rw [SplitMetacyclicTensorGroup.lift_z, map_one, SplitMetacyclicTensorGroup.z_eq_one]; rfl
  have hright : φ.comp ψ = MonoidHom.id _ := by
    refine MetacyclicTensorGroup.hom_ext ?_ ?_ ?_ ?_ <;>
      dsimp only [φ, ψ, MonoidHom.comp_apply, MonoidHom.id_apply]
    · rw [MetacyclicTensorGroup.lift_u, SplitMetacyclicTensorGroup.lift_u]; rfl
    · rw [MetacyclicTensorGroup.lift_v, map_one, hvA]; rfl
    · rw [MetacyclicTensorGroup.lift_w, SplitMetacyclicTensorGroup.lift_w]; rfl
    · rw [MetacyclicTensorGroup.lift_z, map_one, hzA]; rfl
  exact
    { toFun := φ
      invFun := ψ
      map_mul' := map_mul φ
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright }

/-- For a finite split metacyclic group $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and
$(m - 1)^n \equiv 1 \pmod m$, `SplitMetacyclicTensorGroup m n` is canonically isomorphic to
`NonabelianTensorSquare G`. -/
noncomputable def splitMetacyclicTensorMulEquivTensorSquare {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    SplitMetacyclicTensorGroup m n ≃*
      NonabelianTensorSquare (MetacyclicGroup m n (m - 1) 0) :=
  (splitMetacyclicTensorMulEquivThmATensor hodd hrn).trans
    (metacyclicTensorMulEquivTensorSquare hodd hn hrn (by simp))

/-- For a finite split metacyclic group $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and
$(m - 1)^n \equiv 1 \pmod m$, `NonabelianTensorSquare G` is isomorphic to
`Multiplicative (ZMod m) × Multiplicative (ZMod n)`. -/
noncomputable def splitMetacyclicTensorSquareMulEquivProd {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    NonabelianTensorSquare (MetacyclicGroup m n (m - 1) 0) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  (splitMetacyclicTensorMulEquivTensorSquare hodd hn hrn).symm.trans
    (splitMetacyclicTensorMulEquivProd m n)

/-! ### 4. Split Exterior Square $G \wedge G$ and Schur Multiplier $M(G)$ -/

private def zmodMulEquivOfEq {a b : ℕ} (h : a = b) :
    Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
  h ▸ MulEquiv.refl _

private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl _

/-- For a finite split metacyclic group $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and
$(m - 1)^n \equiv 1 \pmod m$, `NonabelianExteriorSquare G` is isomorphic to
`Multiplicative (ZMod m)`. -/
noncomputable def splitMetacyclicExteriorMulEquivZMod {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    NonabelianExteriorSquare (MetacyclicGroup m n (m - 1) 0) ≃* Multiplicative (ZMod m) :=
  (metacyclicExteriorMulEquivZMod (s := 0) hodd hn hrn (by simp)).trans
    (zmodMulEquivOfEq (metacyclicExteriorOrder_split hodd hrn))

/-- Canonical isomorphism identifying
`_root_.NonabelianExteriorSquare (MetacyclicGroup m n (m - 1) 0)` with `Multiplicative (ZMod m)`
for $m$ odd. -/
noncomputable def splitMetacyclicCanonicalExteriorMulEquivZMod {m n : ℕ} (hodd : Odd m)
    (hn : 0 < n) (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    _root_.NonabelianExteriorSquare (MetacyclicGroup m n (m - 1) 0) ≃*
      Multiplicative (ZMod m) :=
  exteriorMulEquivCanonical.symm.trans (splitMetacyclicExteriorMulEquivZMod hodd hn hrn)

/-- For $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and $(m - 1)^n \equiv 1 \pmod m$, the
exterior generator $a \wedge b$ has exact order $m$. -/
theorem splitMetacyclicExterior_orderOf_wmul {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    orderOf
      (NonabelianExteriorSquare.wmul
        (MetacyclicGroup.genA : MetacyclicGroup m n (m - 1) 0) MetacyclicGroup.genB) = m := by
  rw [metacyclicExteriorSquare_orderOf_wmul (s := 0) hodd hn hrn (by simp),
    metacyclicExteriorOrder_split hodd hrn]

/-- For a finite split metacyclic group $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and
$(m - 1)^n \equiv 1 \pmod m$, the Schur multiplier `Group.SchurMultiplier G` is isomorphic to
`ZMod (Nat.gcd m (m - 2))`. -/
noncomputable def splitMetacyclicSchurMultiplierAddEquivZMod {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    Group.SchurMultiplier (MetacyclicGroup m n (m - 1) 0) ≃+ ZMod (Nat.gcd m (m - 2)) :=
  (metacyclicSchurMultiplierAddEquivZMod (s := 0) hodd hn hrn (by simp)).trans
    (zmodAddEquivOfEq <| by
      rw [metacyclicExteriorOrder_split hodd hrn, metacyclicCommutatorOrder_split hodd,
        Nat.div_self hodd.pos, odd_gcd_sub_two hodd])

/-- For $G = g(a, b; m, n, m - 1, 0)$ with $m$ odd, $0 < n$, and $(m - 1)^n \equiv 1 \pmod m$, the
Schur multiplier `Group.SchurMultiplier G` is trivial (`Subsingleton`). -/
theorem splitMetacyclicSchurMultiplier_subsingleton {m n : ℕ} (hodd : Odd m) (hn : 0 < n)
    (hrn : (m - 1) ^ n ≡ 1 [MOD m]) :
    Subsingleton (Group.SchurMultiplier (MetacyclicGroup m n (m - 1) 0)) := by
  let e := splitMetacyclicSchurMultiplierAddEquivZMod hodd hn hrn
  have : Subsingleton (ZMod (Nat.gcd m (m - 2))) := by
    rw [odd_gcd_sub_two hodd]; infer_instance
  exact e.toEquiv.subsingleton

/-! ### 5. Bridge to `SplitMetacyclicGroup` and Concrete Non-Vacuity Witnesses -/

/-- Unit $u = r^{-1} \in (\mathbb{Z}/m\mathbb{Z})^\times$ matching the right-conjugation convention
$b^{-1} a b = a^r$ of `MetacyclicGroup m n r 0` to `SplitMetacyclicGroup`'s left-conjugation
convention $s a s^{-1} = a^u$. -/
def splitMetacyclicUnit {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) : (ZMod m)ˣ :=
  (ZMod.unitOfCoprime r (coprime_of_pow_modEq_one hn hrn))⁻¹

/-- The unit `splitMetacyclicUnit hn hrn` satisfies $u^n = 1$ in
$(\mathbb{Z}/m\mathbb{Z})^\times$. -/
theorem splitMetacyclicUnit_pow {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    (splitMetacyclicUnit hn hrn) ^ n = 1 := by
  let ur := ZMod.unitOfCoprime r (coprime_of_pow_modEq_one hn hrn)
  have hur_n : ur ^ n = 1 := by
    apply Units.ext
    change ((r : ZMod m) ^ n) = 1
    rw [← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hrn
  change ur⁻¹ ^ n = 1
  rw [inv_pow, hur_n, inv_one]

/-- Canonical isomorphism identifying `MetacyclicGroup m n r 0` with
`SplitMetacyclicGroup m n (splitMetacyclicUnit hn hrn) (splitMetacyclicUnit_pow hn hrn)` whenever
$0 < n$ and $r^n \equiv 1 \pmod m$. -/
def metacyclicZeroMulEquivSplitMetacyclic {m n r : ℕ} (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) :
    MetacyclicGroup m n r 0 ≃*
      SplitMetacyclicGroup m n (splitMetacyclicUnit hn hrn)
        (splitMetacyclicUnit_pow hn hrn) := by
  let u := splitMetacyclicUnit hn hrn
  let hu := splitMetacyclicUnit_pow hn hrn
  let S := SplitMetacyclicGroup m n u hu
  let aS : S := SplitMetacyclicGroup.a m n u hu
  let bS : S := SplitMetacyclicGroup.s m n u hu
  have haS_m : aS ^ m = 1 := by
    dsimp [aS]
    rw [SplitMetacyclicGroup.a_def, ← map_pow]
    change SemidirectProduct.inl (Multiplicative.ofAdd (m • (1 : ZMod m))) = 1
    rw [nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  have hbS_n : bS ^ n = (aS ^ 0 : S) := by
    rw [pow_zero]
    dsimp [bS]
    rw [SplitMetacyclicGroup.s_def, ← map_pow]
    change SemidirectProduct.inr (Multiplicative.ofAdd (n • (1 : ZMod n))) = 1
    rw [nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  have hconjS : bS⁻¹ * aS * bS = aS ^ r := by
    have h1 := SplitMetacyclicGroup.conj_s_inl m n u hu (r : ZMod m)
    have hur : (u : ZMod m) * (r : ZMod m) = 1 := by
      let ur := ZMod.unitOfCoprime r (coprime_of_pow_modEq_one hn hrn)
      change ((ur⁻¹ : (ZMod m)ˣ) : ZMod m) * (ur : ZMod m) = 1
      exact Units.inv_mul ur
    rw [hur] at h1
    have har : (SemidirectProduct.inl (Multiplicative.ofAdd (r : ZMod m)) : S) = aS ^ r := by
      dsimp [aS]
      rw [SplitMetacyclicGroup.a_def, ← map_pow]
      congr 1
      change Multiplicative.ofAdd (r : ZMod m) = Multiplicative.ofAdd (r • (1 : ZMod m))
      rw [nsmul_one]
    rw [har, ← SplitMetacyclicGroup.a_def] at h1
    change bS * aS ^ r * bS⁻¹ = aS at h1
    calc bS⁻¹ * aS * bS = bS⁻¹ * (bS * aS ^ r * bS⁻¹) * bS := by rw [h1]
      _ = aS ^ r := by group
  let φ : MetacyclicGroup m n r 0 →* S :=
    MetacyclicGroup.lift aS bS haS_m hbS_n hconjS
  let fn : Multiplicative (ZMod m) →* MetacyclicGroup m n r 0 :=
    zmodHomOfPowEqOne MetacyclicGroup.genA MetacyclicGroup.genA_pow_m
  let fg : Multiplicative (ZMod n) →* MetacyclicGroup m n r 0 :=
    zmodHomOfPowEqOne MetacyclicGroup.genB
      (MetacyclicGroup.genB_pow_n.trans (pow_zero _))
  have hact_one : ∀ x : Multiplicative (ZMod m),
      fn (SplitMetacyclicGroup.action m n u hu (Multiplicative.ofAdd 1) x) =
        fg (Multiplicative.ofAdd 1) * fn x * (fg (Multiplicative.ofAdd 1))⁻¹ := by
    have hhom :
        fn.comp (SplitMetacyclicGroup.action m n u hu (Multiplicative.ofAdd 1)).toMonoidHom =
          (MulAut.conj (fg (Multiplicative.ofAdd 1))).toMonoidHom.comp fn := by
      refine zmodHom_ext ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [SplitMetacyclicGroup.action_ofAdd_one, mul_one, zmodHomOfPowEqOne_ofAdd_one,
        zmodHomOfPowEqOne_ofAdd_one]
      let ur := ZMod.unitOfCoprime r (coprime_of_pow_modEq_one hn hrn)
      have hur_n : ur ^ n = 1 := by
        have h := splitMetacyclicUnit_pow hn hrn
        change ur⁻¹ ^ n = 1 at h
        rwa [inv_pow, inv_eq_one] at h
      have hu_pow : u = ur ^ (n - 1) := by
        apply mul_left_cancel (a := ur)
        calc ur * u = ur * ur⁻¹ := rfl
          _ = 1 := mul_inv_cancel ur
          _ = ur ^ n := hur_n.symm
          _ = ur * ur ^ (n - 1) := by
                obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
                simp [pow_succ']
      have hu_coe : (u : ZMod m) = ((r ^ (n - 1) : ℕ) : ZMod m) := by
        rw [hu_pow, Units.val_pow_eq_pow_val]
        change (r : ZMod m) ^ (n - 1) = ((r ^ (n - 1) : ℕ) : ZMod m)
        rw [Nat.cast_pow]
      have hpow_one : (Multiplicative.ofAdd (u : ZMod m) : Multiplicative (ZMod m)) =
          (Multiplicative.ofAdd 1) ^ (r ^ (n - 1)) := by
        rw [hu_coe]
        change Multiplicative.ofAdd ((r ^ (n - 1) : ℕ) : ZMod m) =
          Multiplicative.ofAdd ((r ^ (n - 1)) • (1 : ZMod m))
        rw [nsmul_one]
      rw [hpow_one, map_pow, zmodHomOfPowEqOne_ofAdd_one,
        MetacyclicGroup.genB_mul_genA_mul_inv hn]
    exact fun x ↦ DFunLike.congr_fun hhom x
  have hact_zpow : ∀ (z : ℤ) (x : Multiplicative (ZMod m)),
      fn (((SplitMetacyclicGroup.action m n u hu (Multiplicative.ofAdd 1)) ^ z) x) =
        (fg (Multiplicative.ofAdd 1)) ^ z * fn x * ((fg (Multiplicative.ofAdd 1)) ^ z)⁻¹ := by
    have hnat : ∀ (k : ℕ) (x : Multiplicative (ZMod m)),
        fn (((SplitMetacyclicGroup.action m n u hu (Multiplicative.ofAdd 1)) ^ k) x) =
          (fg (Multiplicative.ofAdd 1)) ^ k * fn x * ((fg (Multiplicative.ofAdd 1)) ^ k)⁻¹ := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', MulAut.mul_apply, hact_one, ih, pow_succ']
        group
    intro z x
    cases z with
    | ofNat k => simpa using hnat k x
    | negSucc k =>
      let α := SplitMetacyclicGroup.action m n u hu (Multiplicative.ofAdd 1)
      let b0 := fg (Multiplicative.ofAdd 1)
      rw [zpow_negSucc, zpow_negSucc]
      have hinv := hnat (k + 1) ((α ^ (k + 1))⁻¹ x)
      have hcancel : (α ^ (k + 1)) ((α ^ (k + 1))⁻¹ x) = x := by
        change ((α ^ (k + 1)) * (α ^ (k + 1))⁻¹) x = x
        rw [mul_inv_cancel, MulAut.one_apply]
      rw [hcancel] at hinv
      calc fn ((α ^ (k + 1))⁻¹ x)
          = (b0 ^ (k + 1))⁻¹ * (b0 ^ (k + 1) * fn ((α ^ (k + 1))⁻¹ x) * (b0 ^ (k + 1))⁻¹) *
              b0 ^ (k + 1) := by group
        _ = (b0 ^ (k + 1))⁻¹ * fn x * ((b0 ^ (k + 1))⁻¹)⁻¹ := by rw [← hinv, inv_inv]
  let ψ : S →* MetacyclicGroup m n r 0 :=
    SemidirectProduct.lift fn fg fun y ↦ by
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
      have hy : y = (Multiplicative.ofAdd (1 : ZMod n)) ^ z :=
        Multiplicative.toAdd.injective (by rw [← hz]; change _ = z • (1 : ZMod n); rw [zsmul_one])
      refine MonoidHom.ext fun x ↦ ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [hy, map_zpow, map_zpow]
      exact hact_zpow z x
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    refine MetacyclicGroup.hom_ext ?_ ?_
    · dsimp only [φ, ψ, aS, fn, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [MetacyclicGroup.lift_genA, SplitMetacyclicGroup.a_def, SemidirectProduct.lift_inl,
        zmodHomOfPowEqOne_ofAdd_one]
    · dsimp only [φ, ψ, bS, fg, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [MetacyclicGroup.lift_genB, SplitMetacyclicGroup.s_def, SemidirectProduct.lift_inr,
        zmodHomOfPowEqOne_ofAdd_one]
  have hright : φ.comp ψ = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · refine zmodHom_ext ?_
      dsimp only [φ, ψ, aS, fn, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [SemidirectProduct.lift_inl, zmodHomOfPowEqOne_ofAdd_one, MetacyclicGroup.lift_genA,
        ← SplitMetacyclicGroup.a_def]
      rfl
    · refine zmodHom_ext ?_
      dsimp only [φ, ψ, bS, fg, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [SemidirectProduct.lift_inr, zmodHomOfPowEqOne_ofAdd_one, MetacyclicGroup.lift_genB,
        ← SplitMetacyclicGroup.s_def]
      rfl
  exact
    { toFun := φ
      invFun := ψ
      map_mul' := map_mul φ
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright }

/-- Joint concrete non-vacuity check on $G = g(a, b; 3, 2, 2, 0) \cong S_3$: $|G| = 6$, $G$ is
non-abelian, $|G \otimes G| = 6$, $|G \wedge G| = 3$, and $M(G)$ is trivial. -/
theorem nonvacuity_S3_split :
    Nat.card (MetacyclicGroup 3 2 2 0) = 6 ∧
    ¬ IsMulCommutative (MetacyclicGroup 3 2 2 0) ∧
    Nat.card (NonabelianTensorSquare (MetacyclicGroup 3 2 2 0)) = 6 ∧
    Nat.card (_root_.NonabelianExteriorSquare (MetacyclicGroup 3 2 2 0)) = 3 ∧
    Subsingleton (Group.SchurMultiplier (MetacyclicGroup 3 2 2 0)) := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hn : 0 < 2 := by decide
  have hrn : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  refine ⟨?_, ?_, ?_, ?_, splitMetacyclicSchurMultiplier_subsingleton hodd hn hrn⟩
  · simpa using MetacyclicGroup.natCard_eq (m := 3) (n := 2) (r := 2) (s := 0)
      (by decide) hn hrn (by simp)
  · intro hcomm
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let φ : MetacyclicGroup 3 2 2 0 →* Equiv.Perm (Fin 3) :=
      MetacyclicGroup.lift σ τ (by decide) (by decide) (by decide)
    have hmul : (MetacyclicGroup.genA : MetacyclicGroup 3 2 2 0) * MetacyclicGroup.genB =
        MetacyclicGroup.genB * MetacyclicGroup.genA := mul_comm' _ _
    have hφ := congrArg φ hmul
    dsimp only [φ] at hφ
    rw [map_mul, map_mul, MetacyclicGroup.lift_genA, MetacyclicGroup.lift_genB] at hφ
    exact (by decide : σ * τ ≠ τ * σ) hφ
  · rw [Nat.card_congr (splitMetacyclicTensorSquareMulEquivProd hodd hn hrn).toEquiv,
      Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
  · rw [Nat.card_congr (splitMetacyclicCanonicalExteriorMulEquivZMod hodd hn hrn).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Concrete non-vacuity check on Beyl's non-split metacyclic $3$-group
$G = g(a, b; 9, 3, 4, 3)$ of order $27$: $|G| = 27$, $|G \wedge G| = 3$, and $M(G)$ is trivial. -/
theorem nonvacuity_beyl_9_3_4_3 :
    Nat.card (MetacyclicGroup 9 3 4 3) = 27 ∧
    Nat.card (_root_.NonabelianExteriorSquare (MetacyclicGroup 9 3 4 3)) = 3 ∧
    Subsingleton (Group.SchurMultiplier (MetacyclicGroup 9 3 4 3)) := by
  have hodd : Odd 9 := ⟨4, rfl⟩
  have hn : 0 < 3 := by decide
  have hrn : 4 ^ 3 ≡ 1 [MOD 9] := by decide
  have hsr : (9 : ℤ) ∣ (3 : ℤ) * ((4 : ℤ) - 1) := by decide
  have hd : metacyclicExteriorOrder 9 3 4 3 = 3 := by
    rw [metacyclicExteriorOrder_def, emFunc_natCast]
    decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using MetacyclicGroup.natCard_eq (m := 9) (n := 3) (r := 4) (s := 3)
      (by decide) hn hrn hsr
  · rw [Nat.card_congr (metacyclicCanonicalExteriorMulEquivZMod hodd hn hrn hsr).toEquiv,
      Nat.card_congr Multiplicative.toAdd, hd, Nat.card_zmod]
  · simpa using beylMetacyclicSchurMultiplier_subsingleton hodd hn hrn

/-- Concrete non-vacuity check on the split metacyclic $3$-group $G = g(a, b; 9, 9, 4, 0)$ of
order $81$: $|G| = 81$, $|G \wedge G| = 9$, and $|M(G)| = 3$ (nontrivial Schur multiplier). -/
theorem nonvacuity_split_nontrivial_schur_9_9_4_0 :
    Nat.card (MetacyclicGroup 9 9 4 0) = 81 ∧
    Nat.card (_root_.NonabelianExteriorSquare (MetacyclicGroup 9 9 4 0)) = 9 ∧
    Nat.card (Group.SchurMultiplier (MetacyclicGroup 9 9 4 0)) = 3 := by
  have hodd : Odd 9 := ⟨4, rfl⟩
  have hn : 0 < 9 := by decide
  have hrn : 4 ^ 9 ≡ 1 [MOD 9] := by decide
  have hsr : (9 : ℤ) ∣ (0 : ℤ) * ((4 : ℤ) - 1) := by decide
  have hd : metacyclicExteriorOrder 9 9 4 0 = 9 := by
    rw [metacyclicExteriorOrder_def, emFunc_natCast]
    decide
  have ht : metacyclicCommutatorOrder 9 4 = 3 := by
    rw [metacyclicCommutatorOrder_def]
    decide
  refine ⟨?_, ?_, ?_⟩
  · simpa using MetacyclicGroup.natCard_eq (m := 9) (n := 9) (r := 4) (s := 0)
      (by decide) hn hrn hsr
  · rw [Nat.card_congr (metacyclicCanonicalExteriorMulEquivZMod hodd hn hrn hsr).toEquiv,
      Nat.card_congr Multiplicative.toAdd, hd, Nat.card_zmod]
  · rw [Nat.card_congr (metacyclicSchurMultiplierAddEquivZMod hodd hn hrn hsr).toEquiv,
      hd, ht, show 9 / 3 = 3 by decide, Nat.card_zmod]

/-- Concrete witness on $G = g(a, b; 3, 2, 2, 0) \cong S_3$ (satisfying $m = 3$ odd, $n = 2 > 0$,
$2^2 \equiv 1 \pmod 3$, and $3 \mid 0 \cdot (2 - 1)$) showing that
$a^{a^\varphi} = a [a, a^\varphi]$ holds in $\nu(G)$ whereas the relation
$a^{a^\varphi} = a [a, b^\varphi]$ fails. -/
theorem erratum_thr2_conj_genA_ne_mul_u :
    let a : MetacyclicGroup 3 2 2 0 := MetacyclicGroup.genA
    let b : MetacyclicGroup 3 2 2 0 := MetacyclicGroup.genB
    rconj (NuGroup.inlHom a) (NuGroup.inrHom a) = NuGroup.inlHom a * nuComm a a ∧
    rconj (NuGroup.inlHom a) (NuGroup.inrHom a) ≠ NuGroup.inlHom a * nuComm a b := by
  intro a b
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [rconj_def, nuComm_def, rcomm_def]
    group
  · have hrho := congrArg rhoHom h
    simp only [map_rconj, map_mul, rhoHom_inlHom, rhoHom_inrHom, rhoHom_nuComm,
      rconj_self, rcomm_def] at hrho
    have hab : a⁻¹ * b⁻¹ * a * b = a := by
      dsimp [a, b]
      rw [MetacyclicGroup.rcomm_genA_genB]
      norm_num
    rw [hab] at hrho
    have ha1 : a = 1 := by
      apply mul_left_cancel (a := a)
      rw [mul_one]
      exact hrho.symm
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let φ : MetacyclicGroup 3 2 2 0 →* Equiv.Perm (Fin 3) :=
      MetacyclicGroup.lift σ τ (by decide) (by decide) (by decide)
    have hφa : φ a = 1 := by rw [ha1, map_one]
    dsimp [a] at hφa
    rw [MetacyclicGroup.lift_genA] at hφa
    exact (by decide : σ ≠ 1) hφa

end Papers.arxiv_2510_16178
