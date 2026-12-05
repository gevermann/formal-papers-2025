module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Algebra.Group.Conj
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.SU2.BinaryDihedral
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Cyclic Subgroups, Dihedral Presentations, and Character Tables

Formalization of $\mathbf{C}_n$, $\mathbb{C}_{n,q}$, and $D_{2^k(2r+1)}$ (presentation, semidirect
product, binary-dihedral specialization, abelianization, conjugacy classes, irreducible
representations, and character table) from José Luis Cisneros-Molina and Meral Tosun,
*"McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under
standard Lean axioms.

## Main declarations

* `zeta`, `isPrimitiveRoot_zeta`, `sum_zeta_pow_mul_of_not_dvd`,
  `sum_Ico_zeta_pow_mul_of_not_dvd`, `sum_zeta_pow_mul_of_dvd`, `cyclicSubgroupU2`,
  `cyclicSubgroupU2Equiv`, `cyclicIrrep`,
  `cyclicIrreducibleCharactersEquiv`, `cyclicNatRep`, `cyclicNatRepEquivProd`.
* `DihedralPresented`, `dihedralPresentedEquivSemidirect`, `card_dihedralPresented`,
  `dihedralNormalFormEquiv`, `dihedralPresentedTwoEquivQuaternion`,
  `dihedralPresentedTwoEquivBinaryDihedral`, `abelianizationDihedralEquiv`.
* `dihedralPresented_conj_normalForm`, `dihedralClassOne`, `dihedralClassTwo`, `dihedralClassOdd`,
  `dihedralConjClassesEquiv`, `card_conjClasses_dihedralPresented`.
* `dihedralAlpha`, `dihedralRho`, `dihedralRho_two_zero_mem_su2`, `dihedralRho_small`,
  `isIrreducible_dihedralRho`, `dihedralRho_zero_equiv`, `dihedralRho_oddOrder_equiv`,
  `dihedralRho_add_halfPow_equiv`, `dihedralRho_sub_equiv`, `dihedralIrreducibleCharactersEquiv`.

## Source correspondence

* `sssec:Cn`, `tab:CT.Cq`, `ssec:Cnq`: `zeta`, `cyclicSubgroupU2`, `cyclicSubgroupU2Equiv`,
  `cyclicIrrep`, `character_cyclicIrrep`, `cyclicIrreducibleCharactersEquiv`, `cyclicNatRep`,
  `cyclicNatRepEquivProd`.
* `ssec:D2k2r+1`, `eq:f83e6c`, `lem:Ab.D`: `DihedralPresented`,
  `dihedralPresentedEquivSemidirect`, `card_dihedralPresented`,
  `dihedralPresentedTwoEquivQuaternion`,
  `dihedralPresentedTwoEquivBinaryDihedral`, `abelianizationDihedralEquiv`.
* `rem:Notation`, `conjugacy-classes`, `eq:1437a3`: `dihedralPresented_conj_normalForm`,
  `dihedralClassOne`, `dihedralClassTwo`, `dihedralClassOdd`, `dihedralConjClassesEquiv`,
  `card_conjClasses_dihedralPresented`.
* `rem:k=2`, `eq:abea1a`, `eq:srou=0`, `srou.neq0`, `eq:l1`, `prop:t=0`, `prop:t=2r+1`,
  `prop:2-dim.iso`, `tab:CT.D`: `dihedralAlpha`, `dihedralRho`, `dihedralRho_two_zero_mem_su2`,
  `dihedralRho_small`, `isIrreducible_dihedralRho`, `dihedralRho_zero_equiv`,
  `dihedralRho_oddOrder_equiv`, `dihedralRho_add_halfPow_equiv`, `dihedralRho_sub_equiv`,
  `dihedralIrreducibleCharactersEquiv`.
-/

public section

namespace Papers.arxiv_2507_23171

open Multiplicative (ofAdd toAdd)
open SemidirectProduct (inl inr)
open TauCeti (SU2 card_irreducibleCharacters character_mem_irreducibleCharacters
  irreducibleCharacters)
open TauCeti.ClassFunction (characterPairing characterPairing_ofCharacter
  characterPairing_ofCharacter_eq_finrank ofCharacter)
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ
private theorem bij_of_inj_card {α β : Type*} [Finite α] [Finite β] {f : α → β} (hf :
    Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f := by
  let e : β ≃ α := (Finite.equivFin β).trans ((finCongr hc.symm).trans (Finite.equivFin α).symm)
  exact ⟨hf, fun b ↦ let ⟨a, ha⟩ := Finite.surjective_of_injective (e.injective.comp hf) (e b)
    ⟨a, e.injective ha⟩⟩
private theorem bij_of_surj_card {α β : Type*} [Finite α] [Finite β] {f : α → β} (hf :
    Function.Surjective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f := by
  have hfg : Function.LeftInverse f (fun b ↦ (hf b).choose) := fun b ↦ (hf b).choose_spec
  have hg := bij_of_inj_card hfg.injective hc.symm
  exact ⟨fun a₁ a₂ h ↦ by
    obtain ⟨b₁, rfl⟩ := hg.2 a₁; obtain ⟨b₂, rfl⟩ := hg.2 a₂
    rw [hfg b₁, hfg b₂] at h; rw [h], hf⟩
private def zmodMulHom {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) : Multiplicative
    (ZMod n) →* G :=
  AddMonoidHom.toMultiplicative (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    change Additive.ofMul (g ^ (n : ℤ)) = 0; rw [zpow_natCast, hg]; rfl⟩)
private theorem zmodMulHom_intCast {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) (k : ℤ)
    : zmodMulHom n g hg (ofAdd (k : ZMod n)) = g ^ k := by
  change Additive.toMul (ZMod.lift n _ (k : ZMod n)) = g ^ k; rw [ZMod.lift_coe]; rfl
private theorem zmodMulHom_natCast {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) (m : ℕ)
    : zmodMulHom n g hg (ofAdd (m : ZMod n)) = g ^ m := by
  simpa using zmodMulHom_intCast n g hg m
@[simp] private theorem zmodMulHom_one {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    zmodMulHom n g hg (ofAdd 1) = g := by simpa using zmodMulHom_natCast n g hg 1
private theorem zmod_hom_ext {H : Type*} [Group H] {n : ℕ} {f g : Multiplicative (ZMod n) →* H}
    (h : f (ofAdd 1) = g (ofAdd 1)) : f = g :=
  MonoidHom.ext fun m ↦ by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective m.toAdd
    rw [show m = ofAdd 1 ^ z by rw [← ofAdd_zsmul, zsmul_one, hz, ofAdd_toAdd],
      map_zpow, map_zpow, h]
private theorem coe_unitary_pow (u : U2) (m : ℕ) : ((u ^ m : U2) : Mat2) = (u : Mat2) ^ m := by
  induction m with | zero => rfl | succ m ih => rw [pow_succ, pow_succ, Submonoid.coe_mul, ih]
private theorem two_pow_split {k : ℕ} (hk : 1 ≤ k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
private theorem neg_one_pow_two_mul (n : ℕ) : (-1 : ℂ) ^ (2 * n) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]
private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, neg_one_pow_two_mul]

/-! ### Primitive Roots of Unity and Cyclic Subgroups of `U(2)` -/
/-- The canonical complex root of unity $\exp(2\pi i / n)$. -/
noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
theorem zeta_def (n : ℕ) : zeta n = Complex.exp (2 * Real.pi * Complex.I / n) := by rfl
theorem isPrimitiveRoot_zeta {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'
@[simp] theorem zeta_ne_zero (n : ℕ) : zeta n ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem zeta_pow_self (n : ℕ) : zeta n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact pow_zero _
  exact (isPrimitiveRoot_zeta hn).pow_eq_one
private theorem zeta_pow_mod (n m : ℕ) : zeta n ^ (m % n) = zeta n ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n]; rw [pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
private theorem zeta_pow_add_val (n : ℕ) [NeZero n] (a b : ZMod n) (m : ℕ) : zeta n ^ ((a +
    b).val * m) = zeta n ^ (a.val * m) * zeta n ^ (b.val * m) := by
  symm; rw [← pow_add, ← add_mul, ← zeta_pow_mod n ((a.val + b.val) * m), ← Nat.mod_mul_mod,
    ← ZMod.val_add, zeta_pow_mod]
theorem star_zeta (n : ℕ) : star (zeta n) = (zeta n)⁻¹ := by
  rw [zeta, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp [map_ofNat]; ring
private theorem conj_zeta (n : ℕ) : (starRingEnd ℂ) (zeta n) = (zeta n)⁻¹ := by
  rw [← Complex.star_def, star_zeta]
private theorem mul_conj_zeta_pow (n m : ℕ) : zeta n ^ m * (starRingEnd ℂ) (zeta n) ^ m = 1 := by
  rw [conj_zeta, ← mul_pow, mul_inv_cancel₀ (zeta_ne_zero n), one_pow]
theorem zeta_pow_half {k : ℕ} (hk : 1 ≤ k) : zeta (2 ^ k) ^ (2 ^ (k - 1)) = -1 := by
  have hk' : (2 : ℂ) ^ k = 2 * (2 : ℂ) ^ (k - 1) := by exact_mod_cast (two_pow_split hk).symm
  have h20 : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [zeta, ← Complex.exp_nat_mul]; push_cast
  rw [show (2 : ℂ) ^ (k - 1) * (2 * ↑Real.pi * Complex.I / (2 : ℂ) ^ k) = ↑Real.pi * Complex.I by
    rw [hk']; field_simp [h20], Complex.exp_pi_mul_I]
theorem sum_zeta_pow_mul_of_not_dvd {n t : ℕ} (hn : 0 < n) (ht : ¬ n ∣ t) : ∑ q ∈ Finset.range n,
    zeta n ^ (t * q) = 0 := by
  have hne : zeta n ^ t ≠ 1 := fun h1 ↦ ht ((isPrimitiveRoot_zeta hn).dvd_of_pow_eq_one t h1)
  have hmul : (zeta n ^ t - 1) * ∑ q ∈ Finset.range n, (zeta n ^ t) ^ q = 0 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm t n, pow_mul, zeta_pow_self, one_pow,
      sub_self]
  simpa only [← pow_mul] using (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
theorem sum_Ico_zeta_pow_mul_of_not_dvd {n t : ℕ} (hn : 0 < n) (ht : ¬ n ∣ t) : ∑ q ∈ Finset.Ico
    1 n, zeta n ^ (t * q) = -1 := by
  have hs : ∑ q ∈ Finset.range n, zeta n ^ (t * q) = 1 + ∑ q ∈ Finset.Ico 1 n, zeta n ^ (t * q) :=
    by rw [← Finset.sum_range_add_sum_Ico _ hn]; simp
  linear_combination sum_zeta_pow_mul_of_not_dvd hn ht - hs
theorem sum_zeta_pow_mul_of_dvd (n : ℕ) {t : ℕ} (ht : n ∣ t) : ∑ q ∈ Finset.range n, zeta n ^ (t
    * q) = n := by
  rcases ht with ⟨m, rfl⟩
  have h (q : ℕ) : zeta n ^ (n * m * q) = 1 := by rw [mul_assoc, pow_mul, zeta_pow_self, one_pow]
  simp [h]
/-- Diagonal $2 \times 2$ matrix $\mathrm{diag}(\zeta_n, \zeta_n^q)$ for $\mathbb{C}_{n,q}$. -/
noncomputable def cyclicGenMatrix (n q : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![zeta n, zeta n ^ q]
theorem cyclicGenMatrix_def (n q : ℕ) :
    cyclicGenMatrix n q = Matrix.diagonal ![zeta n, zeta n ^ q] := by rfl
theorem cyclicGenMatrix_mem_unitaryGroup (n q : ℕ) : cyclicGenMatrix n q ∈ Matrix.unitaryGroup
    (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; have hz := by simpa using mul_conj_zeta_pow n 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cyclicGenMatrix, Matrix.mul_apply, Fin.sum_univ_two, hz, mul_conj_zeta_pow n q]
/-- Unitary generator of $\mathbb{C}_{n,q}$ in $U(2)$. -/
noncomputable def cyclicGenU2 (n q : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨cyclicGenMatrix n q, cyclicGenMatrix_mem_unitaryGroup n q⟩
theorem coe_cyclicGenU2 (n q : ℕ) :
    (cyclicGenU2 n q : Matrix (Fin 2) (Fin 2) ℂ) = cyclicGenMatrix n q := by rfl
/-- Cyclic matrix subgroup $\mathbb{C}_{n,q} \le U(2)$. -/
noncomputable def cyclicSubgroupU2 (n q : ℕ) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  Subgroup.zpowers (cyclicGenU2 n q)
theorem cyclicSubgroupU2_def (n q : ℕ) :
    cyclicSubgroupU2 n q = Subgroup.zpowers (cyclicGenU2 n q) := by rfl
theorem cyclicGenMatrix_pred_mem_specialUnitaryGroup {n : ℕ} (hn : 1 ≤ n) : cyclicGenMatrix n (n
    - 1) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨cyclicGenMatrix_mem_unitaryGroup n (n - 1), ?_⟩
  change (cyclicGenMatrix n (n - 1)).det = 1
  rw [cyclicGenMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_succ', Nat.sub_add_cancel hn, zeta_pow_self]
/-- Group isomorphism between $\mathbb{C}_{n,q}$ and `Multiplicative (ZMod n)` for $0 < n$. -/
noncomputable def cyclicSubgroupU2Equiv (n q : ℕ) (hn : 0 < n) : cyclicSubgroupU2 n q ≃*
    Multiplicative (ZMod n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hpow : cyclicGenU2 n q ^ n = 1 := by
    have hzq : (zeta n ^ q) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
    apply Subtype.ext; rw [coe_unitary_pow, Submonoid.coe_one]; ext i j
    fin_cases i <;> fin_cases j <;> simp [cyclicGenU2, cyclicGenMatrix, Matrix.diagonal_pow, hzq]
  let φ := (zmodMulHom n (cyclicGenU2 n q) hpow).codRestrict (cyclicSubgroupU2 n q) fun m ↦ by
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, ofAdd (a : ZMod n) = m :=
      ⟨m.toAdd.val, congrArg ofAdd (ZMod.natCast_zmod_val m.toAdd)⟩
    rw [zmodMulHom_natCast]; exact Subgroup.npow_mem_zpowers _ a
  refine (MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one _).mpr fun m hm ↦ ?_, ?_⟩).symm
  · let a := m.toAdd.val
    have hm' : ofAdd (a : ZMod n) = m := congrArg ofAdd (ZMod.natCast_zmod_val m.toAdd)
    rw [← hm'] at hm
    have h00 : ((zmodMulHom n (cyclicGenU2 n q) hpow (ofAdd (a : ZMod n)) : U2) : Mat2) 0 0 = 1 :=
      by change ((φ (ofAdd (a : ZMod n))).1 : Mat2) 0 0 = 1; rw [hm]; rfl
    rw [zmodMulHom_natCast, coe_unitary_pow] at h00
    simp only [cyclicGenU2, cyclicGenMatrix, Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
      at h00
    exact toAdd.injective (ZMod.val_injective n (by
      simpa [a] using Nat.eq_zero_of_dvd_of_lt
        ((isPrimitiveRoot_zeta hn).dvd_of_pow_eq_one _ h00) m.toAdd.val_lt))
  · rintro ⟨_, k, rfl⟩; exact ⟨ofAdd (k : ZMod n), Subtype.ext (zmodMulHom_intCast n _ hpow k)⟩
/-- One-dimensional irreducible representation $\beta_j$ of $\mathbf{C}_n$. -/
noncomputable def cyclicIrrep (n : ℕ) [NeZero n] (j : ZMod n) : Representation ℂ (Multiplicative
    (ZMod n)) ℂ where
  toFun g := zeta n ^ (g.toAdd.val * j.val) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := LinearMap.ext fun z ↦ by
    simp only [toAdd_mul, LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply, smul_eq_mul, zeta_pow_add_val]; ring
@[simp] theorem cyclicIrrep_apply (n : ℕ) [NeZero n] (j l : ZMod n) (z : ℂ) :
    cyclicIrrep n j (ofAdd l) z = zeta n ^ (l.val * j.val) * z := by rfl
instance isIrreducible_cyclicIrrep (n : ℕ) [NeZero n] (j : ZMod n) : (cyclicIrrep n
    j).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
@[simp] theorem character_cyclicIrrep (n : ℕ) [NeZero n] (j l : ZMod n) : (cyclicIrrep n
    j).character (ofAdd l) = zeta n ^ (l.val * j.val) := by
  simp [Representation.character, cyclicIrrep]
/-- Bijection between `ZMod n` and the irreducible complex characters of $\mathbf{C}_n$. -/
noncomputable def cyclicIrreducibleCharactersEquiv (n : ℕ) [NeZero n] : ZMod n ≃
    irreducibleCharacters ℂ (Multiplicative (ZMod n)) := by
  refine Equiv.ofBijective (fun j ↦ ⟨(cyclicIrrep n j).character,
      character_mem_irreducibleCharacters _⟩) (bij_of_inj_card (fun j₁ j₂ h ↦ ?_) ?_)
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) with rfl | hn
    · exact Subsingleton.elim j₁ j₂
    · have h1 := congrFun (congrArg Subtype.val h) (ofAdd (1 : ZMod n))
      have hv1 : (1 : ZMod n).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt hn]
      dsimp only at h1; rw [character_cyclicIrrep, character_cyclicIrrep, hv1, one_mul, one_mul]
        at h1
      exact ZMod.val_injective n ((isPrimitiveRoot_zeta (by omega)).pow_inj j₁.val_lt
          j₂.val_lt h1)
  · rw [card_irreducibleCharacters, ← Nat.card_congr ConjClasses.mkEquiv, ← Nat.card_congr ofAdd]
@[simp] theorem cyclicIrreducibleCharactersEquiv_apply (n : ℕ) [NeZero n] (j : ZMod n) :
    (cyclicIrreducibleCharactersEquiv n j).1 = (cyclicIrrep n j).character := by rfl
/-- Natural two-dimensional representation $\rho_{\mathrm{Nat}}$ of $\mathbf{C}_n$. -/
noncomputable def cyclicNatRep (n q : ℕ) [NeZero n] : Representation ℂ (Multiplicative (ZMod n))
    (Fin 2 → ℂ) where
  toFun g := (Matrix.diagonal ![zeta n ^ g.toAdd.val, zeta n ^ (g.toAdd.val * q)]).toLin'
  map_one' := by
    have h1 : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp [Module.End.one_eq_id, h1]
  map_mul' g₁ g₂ := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.diagonal_mul_diagonal]
    have h0 := by simpa using zeta_pow_add_val n g₁.toAdd g₂.toAdd 1
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [toAdd_mul, h0, zeta_pow_add_val]
/-- Decomposition $\rho_{\mathrm{Nat}} \cong \beta_1 \oplus \beta_q$ for $\mathbb{C}_{n,q}$. -/
noncomputable def cyclicNatRepEquivProd (n q : ℕ) [NeZero n] : (cyclicNatRep n q).Equiv
    ((cyclicIrrep n 1).prod (cyclicIrrep n (q : ZMod n))) := by
  refine Representation.Equiv.mk
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun g ↦ LinearMap.ext fun v ↦ ?_
  have h1 : zeta n ^ (g.toAdd.val * (1 : ZMod n).val) = zeta n ^ g.toAdd.val := by
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) with rfl | hn
    · simp [Subsingleton.elim g.toAdd 0]
    · rw [← Nat.cast_one, ZMod.val_natCast_of_lt hn, mul_one]
  have hq : zeta n ^ (g.toAdd.val * (q % n)) = zeta n ^ (g.toAdd.val * q) := by
    rw [← zeta_pow_mod n (g.toAdd.val * (q % n)), Nat.mul_mod_mod, zeta_pow_mod]
  exact Prod.ext
    (by simp [cyclicNatRep, cyclicIrrep, Representation.prod, Matrix.mulVec_diagonal, h1])
    (by simp [cyclicNatRep, cyclicIrrep, Representation.prod, Matrix.mulVec_diagonal, hq])

/-! ### Presentation, Semidirect Product, and Abelianization of `D_{2^k(2r+1)}` -/
/-- Defining relators $x^{2^k}$, $y^{2r+1}$, and $xyx^{-1}y$ on `Fin 2`. -/
def dihedralRels (k r : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (2 ^ k), FreeGroup.of 1 ^ (2 * r + 1),
   FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1}
/-- The presented group $D_{2^k(2r+1)}$. -/
abbrev DihedralPresented (k r : ℕ) : Type := PresentedGroup (dihedralRels k r)
/-- Generator $x$ of `DihedralPresented k r`. -/
def dihedralX (k r : ℕ) : DihedralPresented k r := PresentedGroup.of 0
/-- Generator $y$ of `DihedralPresented k r`. -/
def dihedralY (k r : ℕ) : DihedralPresented k r := PresentedGroup.of 1
@[simp] theorem dihedralX_pow (k r : ℕ) : dihedralX k r ^ (2 ^ k) = 1 := by
  rw [dihedralX, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [dihedralRels])
@[simp] theorem dihedralY_pow (k r : ℕ) : dihedralY k r ^ (2 * r + 1) = 1 := by
  rw [dihedralY, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [dihedralRels])
theorem dihedralX_conj_dihedralY (k r : ℕ) : dihedralX k r * dihedralY k r * (dihedralX k r)⁻¹ =
    (dihedralY k r)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [dihedralX, dihedralY, PresentedGroup.of, PresentedGroup.of, ← map_inv, ← map_mul, ←
    map_mul, ← map_mul]; exact PresentedGroup.one_of_mem (by simp [dihedralRels])
/-- Universal-property constructor for homomorphisms out of `DihedralPresented k r`. -/
def dihedralPresentedLift {G : Type*} [Group G] {k r : ℕ} (gx gy : G) (hx : gx ^ (2 ^ k) = 1) (hy
    : gy ^ (2 * r + 1) = 1) (hxy : gx * gy * gx⁻¹ = gy⁻¹) : DihedralPresented k r →* G :=
  PresentedGroup.toGroup (f := ![gx, gy]) (by
    rintro w (rfl | rfl | rfl) <;> simp [hx, hy, mul_eq_one_iff_eq_inv.mpr hxy])
@[simp] theorem dihedralPresentedLift_x {G : Type*} [Group G] {k r : ℕ} (gx gy : G)
    (hx : gx ^ (2 ^ k) = 1) (hy : gy ^ (2 * r + 1) = 1) (hxy : gx * gy * gx⁻¹ = gy⁻¹) :
    dihedralPresentedLift gx gy hx hy hxy (dihedralX k r) = gx := PresentedGroup.toGroup.of _
@[simp] theorem dihedralPresentedLift_y {G : Type*} [Group G] {k r : ℕ} (gx gy : G)
    (hx : gx ^ (2 ^ k) = 1) (hy : gy ^ (2 * r + 1) = 1) (hxy : gx * gy * gx⁻¹ = gy⁻¹) :
    dihedralPresentedLift gx gy hx hy hxy (dihedralY k r) = gy := PresentedGroup.toGroup.of _
@[ext] theorem dihedralPresented_hom_ext {G : Type*} [Group G] {k r : ℕ} {f g : DihedralPresented
    k r →* G} (hx : f (dihedralX k r) = g (dihedralX k r)) (hy : f (dihedralY k r) = g (dihedralY
    k r)) : f = g :=
  PresentedGroup.ext fun i ↦ by fin_cases i; exacts [hx, hy]
private theorem dihedralX_zpow_conj_dihedralY_zpow (k r : ℕ) (p q : ℤ) : dihedralX k r ^ p *
    dihedralY k r ^ q * dihedralX k r ^ (-p) = if Even p then dihedralY k r ^ q else dihedralY k
    r ^ (-q) := by
  have h1 (q' : ℤ) : dihedralX k r * dihedralY k r ^ q' * (dihedralX k r)⁻¹ =
      dihedralY k r ^ (-q') := by
    simpa [MulAut.conj_apply, dihedralX_conj_dihedralY, inv_zpow, zpow_neg] using
      map_zpow (MulAut.conj (dihedralX k r)) (dihedralY k r) q'
  have hm1 (q' : ℤ) : (dihedralX k r)⁻¹ * dihedralY k r ^ q' * dihedralX k r =
      dihedralY k r ^ (-q') := by
    calc (dihedralX k r)⁻¹ * dihedralY k r ^ q' * dihedralX k r
        = (dihedralX k r)⁻¹ * (dihedralX k r * dihedralY k r ^ (-q') * (dihedralX k r)⁻¹) *
            dihedralX k r := by rw [h1 (-q'), neg_neg]
      _ = dihedralY k r ^ (-q') := by group
  induction p using Int.induction_on generalizing q with
  | zero => simp
  | succ n ih =>
    rw [show dihedralX k r ^ ((n : ℤ) + 1) * dihedralY k r ^ q *
        dihedralX k r ^ (-((n : ℤ) + 1)) =
      dihedralX k r ^ (n : ℤ) * (dihedralX k r * dihedralY k r ^ q * (dihedralX k r)⁻¹) *
          dihedralX k r ^ (-(n : ℤ)) by
        rw [zpow_add_one, neg_add_rev, zpow_add, zpow_neg_one]; group, h1, ih (-q), neg_neg]
    simp only [Int.even_add_one]; by_cases hn : Even (n : ℤ) <;> simp [hn]
  | pred n ih =>
    rw [show dihedralX k r ^ (-(n : ℤ) - 1) * dihedralY k r ^ q *
        dihedralX k r ^ (-(-(n : ℤ) - 1)) =
      dihedralX k r ^ (-(n : ℤ)) * ((dihedralX k r)⁻¹ * dihedralY k r ^ q * dihedralX k r) *
          dihedralX k r ^ (- -(n : ℤ)) by
        rw [sub_eq_add_neg, neg_add_rev, neg_neg, zpow_add, zpow_neg_one, zpow_add, zpow_one]
        group, hm1, ih (-q), neg_neg]
    simp only [Int.even_sub, Int.not_even_one]; by_cases hn : Even (-(n : ℤ)) <;> simp [hn]
theorem dihedralPresented_conj_normalForm (k r : ℕ) (p q r' s' : ℤ) : (dihedralX k r ^ r' *
    dihedralY k r ^ s') * (dihedralX k r ^ p * dihedralY k r ^ q) * (dihedralX k r ^ r' *
    dihedralY k r ^ s')⁻¹ = if Even p then if Even r' then dihedralX k r ^ p * dihedralY k r ^ q
    else dihedralX k r ^ p * dihedralY k r ^ (-q) else if Even r' then dihedralX k r ^ p *
    dihedralY k r ^ (q - 2 * s') else dihedralX k r ^ p * dihedralY k r ^ (-q + 2 * s') := by
  have hcomm (m : ℤ) : dihedralX k r ^ r' * (dihedralX k r ^ p * dihedralY k r ^ m) * dihedralX k
    r ^ (-r') = dihedralX k r ^ p * (dihedralX k r ^ r' * dihedralY k r ^ m * dihedralX k r ^
    (-r')) := by
    have hx : dihedralX k r ^ r' * dihedralX k r ^ p =
        dihedralX k r ^ p * dihedralX k r ^ r' := by
      rw [← zpow_add, ← zpow_add, add_comm]
    rw [← mul_assoc (dihedralX k r ^ r'), hx]; group
  rw [show (dihedralX k r ^ r' * dihedralY k r ^ s') * (dihedralX k r ^ p * dihedralY k r ^ q) *
      (dihedralX k r ^ r' * dihedralY k r ^ s')⁻¹ =
      dihedralX k r ^ r' * (dihedralX k r ^ p * ((dihedralX k r ^ (-p) * dihedralY k r ^ s' *
          dihedralX k r ^ (- -p)) *
        dihedralY k r ^ (q - s'))) * dihedralX k r ^ (-r') by
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, zpow_sub, zpow_neg, neg_neg]; group,
    dihedralX_zpow_conj_dihedralY_zpow]; simp only [even_neg]
  by_cases hp : Even p
  · simp only [hp, ↓reduceIte, ← zpow_add, add_sub_cancel, hcomm,
      dihedralX_zpow_conj_dihedralY_zpow]; by_cases hr' : Even r' <;> simp [hr']
  · simp only [hp, ↓reduceIte, ← zpow_add, show -s' + (q - s') = q - 2 * s' by ring, hcomm,
      dihedralX_zpow_conj_dihedralY_zpow, show -(q - 2 * s') = -q + 2 * s' by ring]
    by_cases hr' : Even r' <;> simp [hr']
/-- Inversion twist action of `Multiplicative (ZMod (2 ^ k))` on
`Multiplicative (ZMod (2 * r + 1))`. -/
def dihedralTwist (k r : ℕ) (hk : 1 ≤ k) : Multiplicative (ZMod (2 ^ k)) →* MulAut
    (Multiplicative (ZMod (2 * r + 1))) where
  toFun g := if ZMod.castHom (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ k) (ZMod 2) g.toAdd = 0 then 1
    else MulEquiv.inv (Multiplicative (ZMod (2 * r + 1)))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    let proj := ZMod.castHom (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ k) (ZMod 2)
    have h2 (z : ZMod 2) : z = 0 ∨ z = 1 := by fin_cases z; exacts [Or.inl rfl, Or.inr rfl]
    change (if proj (g₁.toAdd + g₂.toAdd) = 0 then 1 else MulEquiv.inv _) =
      (if proj g₁.toAdd = 0 then 1 else MulEquiv.inv _) *
        (if proj g₂.toAdd = 0 then 1 else MulEquiv.inv _)
    rw [map_add]
    rcases h2 (proj g₁.toAdd) with h₁ | h₁ <;> rcases h2 (proj g₂.toAdd) with h₂ | h₂ <;>
      rw [h₁, h₂] <;> ext x <;> simp [show (1 + 1 : ZMod 2) = 0 by decide]
/-- Explicit isomorphism $D_{2^k(2r+1)} \cong \mathbf{C}_{2r+1} \rtimes \mathbf{C}_{2^k}$. -/
def dihedralPresentedEquivSemidirect (k r : ℕ) (hk : 1 ≤ k) : DihedralPresented k r ≃*
    (Multiplicative (ZMod (2 * r + 1)) ⋊[dihedralTwist k r hk] Multiplicative (ZMod (2 ^ k))) :=
    by
  let φ := dihedralTwist k r hk
  let fwd : DihedralPresented k r →* (Multiplicative (ZMod (2 *
      r + 1)) ⋊[φ] Multiplicative (ZMod (2 ^ k))) :=
    dihedralPresentedLift (inr (ofAdd 1)) (inl (ofAdd 1))
      (by rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one])
      (by rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one])
      (by
        rw [← map_inv, ← SemidirectProduct.inl_aut (φ := φ) (ofAdd 1) (ofAdd 1)]
        change inl ((if ZMod.castHom _ (ZMod 2) 1 = 0 then 1 else MulEquiv.inv _) (ofAdd 1)) = _
        rw [map_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), MulEquiv.inv_apply,
          map_inv])
  let fn := zmodMulHom (2 * r + 1) (dihedralY k r) (dihedralY_pow k r)
  let fg := zmodMulHom (2 ^ k) (dihedralX k r) (dihedralX_pow k r)
  let bwd := SemidirectProduct.lift (φ := φ) fn fg fun g ↦ zmod_hom_ext (by
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, ofAdd (p : ZMod (2 ^ k)) = g :=
      ⟨g.toAdd.val, congrArg ofAdd (ZMod.natCast_zmod_val g.toAdd)⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, fn, fg,
      zmodMulHom_natCast, zmodMulHom_one]
    have hconj := dihedralX_zpow_conj_dihedralY_zpow k r p 1
    rw [zpow_natCast, zpow_one, zpow_neg, zpow_natCast, zpow_neg_one] at hconj
    have hev : ((p : ZMod 2) = 0) ↔ Even (p : ℤ) := by
      rw [Int.even_natCast, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    change fn ((if ZMod.castHom _ (ZMod 2) (p : ZMod (2 ^ k)) = 0 then 1
      else MulEquiv.inv _) (ofAdd 1)) = _
    rw [show ZMod.castHom (dvd_pow_self 2 (by omega) : 2 ∣ 2 ^ k) (ZMod 2) (p : ZMod (2 ^ k)) =
      (p : ZMod 2) by simp, hconj]
    by_cases hp : Even (p : ℤ)
    · rw [ite_eq_left_iff.mpr fun h0 ↦ (h0 (hev.mpr hp)).elim, ite_eq_left_iff.mpr fun h0 ↦ (h0
        hp).elim, MulAut.one_apply]; exact zmodMulHom_one ..
    · rw [ite_eq_right_iff.mpr fun h0 ↦ (hp (hev.mp h0)).elim, ite_eq_right_iff.mpr fun h0 ↦ (hp
        h0).elim, MulEquiv.inv_apply, map_inv, zmodMulHom_one])
  have hleft : bwd.comp fwd = MonoidHom.id _ := by ext <;> simp [fwd, bwd, fn, fg]
  have hright : fwd.comp bwd = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext <;> apply zmod_hom_ext <;> simp [fwd, bwd, fn, fg]
  exact { toFun := fwd, invFun := bwd, map_mul' := map_mul fwd
          left_inv := DFunLike.congr_fun hleft, right_inv := DFunLike.congr_fun hright }
@[simp] theorem dihedralPresentedEquivSemidirect_x (k r : ℕ) (hk : 1 ≤ k) :
    dihedralPresentedEquivSemidirect k r hk (dihedralX k r) = inr (ofAdd 1) := by
  simp [dihedralPresentedEquivSemidirect]
@[simp] theorem dihedralPresentedEquivSemidirect_y (k r : ℕ) (hk : 1 ≤ k) :
    dihedralPresentedEquivSemidirect k r hk (dihedralY k r) = inl (ofAdd 1) := by
  simp [dihedralPresentedEquivSemidirect]
private instance instSubsingletonDihedralZero (r : ℕ) : Subsingleton (DihedralPresented 0 r) := by
  have hx : dihedralX 0 r = 1 := by simpa using dihedralX_pow 0 r
  have hy2 : dihedralY 0 r ^ 2 = 1 := by
    have hc := dihedralX_conj_dihedralY 0 r; rw [hx, one_mul, inv_one, mul_one] at hc
    rw [sq, ← mul_eq_one_iff_eq_inv.mpr hc]
  have hy : dihedralY 0 r = 1 := by
    calc dihedralY 0 r = (dihedralY 0 r ^ 2) ^ r * dihedralY 0 r := by rw [hy2, one_pow, one_mul]
      _ = dihedralY 0 r ^ (2 * r + 1) := by rw [← pow_mul, ← pow_succ]
      _ = 1 := dihedralY_pow 0 r
  have hall (g : DihedralPresented 0 r) : g = 1 := Subgroup.closure_induction (p :=
      fun g _ ↦ g = 1)
    (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [hx, hy]) rfl
    (fun _ _ _ _ h1 h2 ↦ by rw [h1, h2, mul_one]) (fun _ _ h1 ↦ by rw [h1, inv_one])
    (PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g)
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
instance instFiniteDihedralPresented (k r : ℕ) : Finite (DihedralPresented k r) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · infer_instance
  exact Finite.of_equiv _ (SemidirectProduct.equivProd.symm.trans
    (dihedralPresentedEquivSemidirect k r hk).symm.toEquiv)
/-- Scoped `Fintype` instance on `DihedralPresented k r`. -/
noncomputable scoped instance instFintypeDihedralPresented (k r : ℕ) :
    Fintype (DihedralPresented k r) :=
  Fintype.ofFinite _
theorem card_dihedralPresented (k r : ℕ) (hk : 1 ≤ k) : Nat.card (DihedralPresented k r) = 2 ^ k
    * (2 * r + 1) := by
  rw [Nat.card_congr (dihedralPresentedEquivSemidirect k r hk).toEquiv, SemidirectProduct.card, ←
    Nat.card_congr ofAdd, ← Nat.card_congr ofAdd, Nat.card_zmod, Nat.card_zmod, mul_comm]
theorem dihedralX_zpow_mul_dihedralY_zpow_eq_iff {k r : ℕ} (hk : 1 ≤ k) (p₁ q₁ p₂ q₂ : ℤ) :
    dihedralX k r ^ p₁ * dihedralY k r ^ q₁ = dihedralX k r ^ p₂ * dihedralY k r ^ q₂ ↔ (p₁ :
    ZMod (2 ^ k)) = (p₂ : ZMod (2 ^ k)) ∧ (q₁ : ZMod (2 * r + 1)) = (q₂ : ZMod (2 * r + 1)) := by
  let e := dihedralPresentedEquivSemidirect k r hk
  have he (p q : ℤ) : e (dihedralX k r ^ p * dihedralY k r ^ q) = ⟨dihedralTwist k r hk (ofAdd (p
    : ZMod (2 ^ k))) (ofAdd (q : ZMod (2 * r + 1))), ofAdd (p : ZMod (2 ^ k))⟩ := by
    rw [map_mul, map_zpow, map_zpow, dihedralPresentedEquivSemidirect_x,
      dihedralPresentedEquivSemidirect_y, ← SemidirectProduct.inr.map_zpow, ←
      SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul, ← ofAdd_zsmul, zsmul_one, zsmul_one]
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  rw [← e.injective.eq_iff, he, he, SemidirectProduct.ext_iff, ofAdd.injective.eq_iff]
  exact ⟨fun ⟨hq, hp⟩ ↦ ⟨hp, ofAdd.injective ((dihedralTwist k r hk _).injective (hp ▸ hq))⟩,
    fun ⟨hp, hq⟩ ↦ by rw [hp, hq]; exact ⟨rfl, rfl⟩⟩
/-- Canonical normal-form bijection `(p, q) ↦ x ^ p * y ^ q` on `DihedralPresented k r`. -/
noncomputable def dihedralNormalFormEquiv (k r : ℕ) (hk : 1 ≤ k) : Fin (2 ^ k) × Fin (2 * r + 1)
    ≃ DihedralPresented k r := by
  refine Equiv.ofBijective (fun pq ↦ dihedralX k r ^ pq.1.val * dihedralY k r ^ pq.2.val)
    (bij_of_inj_card ?_ ?_)
  · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h; simp only [← zpow_natCast] at h
    obtain ⟨hp, hq⟩ := (dihedralX_zpow_mul_dihedralY_zpow_eq_iff hk _ _ _ _).mp h
    simp only [Int.cast_natCast] at hp hq
    have hp' := congrArg ZMod.val hp; have hq' := congrArg ZMod.val hq
    rw [ZMod.val_natCast_of_lt p₁.isLt, ZMod.val_natCast_of_lt p₂.isLt] at hp'
    rw [ZMod.val_natCast_of_lt q₁.isLt, ZMod.val_natCast_of_lt q₂.isLt] at hq'
    exact Prod.ext (Fin.ext hp') (Fin.ext hq')
  · rw [card_dihedralPresented k r hk, Nat.card_prod, Nat.card_fin, Nat.card_fin]
@[simp] theorem dihedralNormalFormEquiv_apply (k r : ℕ) (hk : 1 ≤ k) (pq : Fin (2 ^ k) × Fin (2 *
    r + 1)) : dihedralNormalFormEquiv k r hk pq = dihedralX k r ^ pq.1.val * dihedralY k r ^
    pq.2.val := by
  rfl
/-- Isomorphism $D_{4(2r+1)} \cong Q_{2r+1}$ when $k = 2$. -/
noncomputable def dihedralPresentedTwoEquivQuaternion (r : ℕ) : DihedralPresented 2 r ≃*
    QuaternionGroup (2 * r + 1) := by
  let n := 2 * r + 1; have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
  have ha2 : QuaternionGroup.a (2 : ZMod (2 * n)) = (QuaternionGroup.a 1) ^ 2 := by
    rw [QuaternionGroup.a_one_pow, Nat.cast_ofNat]
  let fwd : DihedralPresented 2 r →* QuaternionGroup n :=
    dihedralPresentedLift (QuaternionGroup.xa 0) (QuaternionGroup.a 2)
      (QuaternionGroup.xa_pow_four 0) (by rw [ha2, ← pow_mul, QuaternionGroup.a_one_pow_n]) (by
        have hinv : (QuaternionGroup.xa (0 : ZMod (2 * n)))⁻¹ = QuaternionGroup.xa n :=
          inv_eq_of_mul_eq_one_right (by
            rw [QuaternionGroup.xa_mul_xa, show ((n : ZMod (2 * n)) + n - 0) = 0 by
              push_cast [n] at h2n ⊢; linear_combination h2n, QuaternionGroup.a_zero])
        have hainv : (QuaternionGroup.a (2 : ZMod (2 * n)))⁻¹ = QuaternionGroup.a (-2) :=
          inv_eq_of_mul_eq_one_right (by
            rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])
        rw [hinv, hainv, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
        congr 1; push_cast [n] at h2n ⊢; linear_combination h2n)
  have : Finite (QuaternionGroup n) := by dsimp [n]; infer_instance
  refine MulEquiv.ofBijective fwd (bij_of_surj_card ?_ ?_)
  · have hrot : fwd (dihedralX 2 r ^ 2 * dihedralY 2 r ^ (r + 1)) = QuaternionGroup.a 1 := by
      rw [map_mul, map_pow, map_pow, show fwd (dihedralX 2 r) = QuaternionGroup.xa 0 from
        dihedralPresentedLift_x .., show fwd (dihedralY 2 r) = QuaternionGroup.a 2 from
        dihedralPresentedLift_y .., QuaternionGroup.xa_sq, ha2, ← pow_mul,
        QuaternionGroup.a_one_pow, QuaternionGroup.a_mul_a]
      congr 1; push_cast [n] at h2n ⊢; linear_combination h2n
    rintro (i | i)
    · exact ⟨(dihedralX 2 r ^ 2 * dihedralY 2 r ^ (r + 1)) ^ i.val, by
        rw [map_pow, hrot, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]⟩
    · exact ⟨dihedralX 2 r * (dihedralX 2 r ^ 2 * dihedralY 2 r ^ (r + 1)) ^ i.val, by
        rw [map_mul, map_pow, hrot, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, show fwd
          (dihedralX 2 r) = QuaternionGroup.xa 0 from dihedralPresentedLift_x ..,
          QuaternionGroup.xa_mul_a, zero_add]⟩
  · rw [card_dihedralPresented 2 r (by omega)]; dsimp [n]
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
/-- Isomorphism $D_{4(2r+1)} \cong \mathrm{BD}_{2(2r+1)} \le SU(2)$ when $k = 2$. -/
noncomputable def dihedralPresentedTwoEquivBinaryDihedral (r : ℕ) : DihedralPresented 2 r ≃*
    SU2.binaryDihedralSubgroup (2 * r + 1) :=
  (dihedralPresentedTwoEquivQuaternion r).trans (SU2.binaryDihedralEquiv (2 * r + 1))
/-- Explicit isomorphism $\mathrm{Ab}(D_{2^k(2r+1)}) \cong \mathbf{C}_{2^k}$. -/
def abelianizationDihedralEquiv (k r : ℕ) : Group.Abelianization (DihedralPresented k r) ≃*
    Multiplicative (ZMod (2 ^ k)) := by
  let fwd : Group.Abelianization (DihedralPresented k r) →* Multiplicative (ZMod (2 ^ k)) :=
    Group.Abelianization.lift (dihedralPresentedLift (ofAdd 1) 1
      (by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]) (one_pow _) (by simp))
  let bwd := zmodMulHom (2 ^ k) (Group.Abelianization.of (dihedralX k r))
    (by rw [← map_pow, dihedralX_pow, map_one])
  have hy_one : Group.Abelianization.of (dihedralY k r) = 1 := by
    let ax := Group.Abelianization.of (dihedralX k r); let ay :=
      Group.Abelianization.of (dihedralY k r)
    have hconj : ax * ay * ax⁻¹ = ay⁻¹ := by
      dsimp [ax, ay]
      rw [← Group.Abelianization.of.map_inv, ← Group.Abelianization.of.map_mul,
        ← Group.Abelianization.of.map_mul,
        dihedralX_conj_dihedralY, Group.Abelianization.of.map_inv]
    have hcomm : ax * ay * ax⁻¹ = ay := by rw [mul_comm ax ay, mul_assoc, mul_inv_cancel, mul_one]
    have hay2 : ay ^ 2 = 1 := by rw [sq, ← mul_eq_one_iff_eq_inv.mpr (hcomm.symm.trans hconj)]
    calc ay = (ay ^ 2) ^ r * ay := by rw [hay2, one_pow, one_mul]
      _ = Group.Abelianization.of (dihedralY k r ^ (2 * r + 1)) := by
          rw [map_pow, ← pow_mul, ← pow_succ]
      _ = 1 := by rw [dihedralY_pow, map_one]
  have hleft : bwd.comp fwd = MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext; ext <;> simp [fwd, bwd, hy_one]
  have hright : fwd.comp bwd = MonoidHom.id _ := zmod_hom_ext (by simp [fwd, bwd])
  exact { toFun := fwd, invFun := bwd, map_mul' := map_mul fwd
          left_inv := DFunLike.congr_fun hleft, right_inv := DFunLike.congr_fun hright }
@[simp] theorem abelianizationDihedralEquiv_of_x (k r : ℕ) : abelianizationDihedralEquiv k r
    (Group.Abelianization.of (dihedralX k r)) = ofAdd 1 := by
  simp [abelianizationDihedralEquiv]
@[simp] theorem abelianizationDihedralEquiv_of_y (k r : ℕ) : abelianizationDihedralEquiv k r
    (Group.Abelianization.of (dihedralY k r)) = 1 := by
  simp [abelianizationDihedralEquiv]

/-! ### Conjugacy Classes of `D_{2^k(2r+1)}` -/
/-- Singleton conjugacy class $\mathsf{1}_l = \{x^{2l}\}$. -/
def dihedralClassOne (k r : ℕ) (l : Fin (2 ^ (k - 1))) : ConjClasses (DihedralPresented k r) :=
  ConjClasses.mk (dihedralX k r ^ (2 * l.val))
/-- Two-element conjugacy class $\mathsf{2}_{l,q} = \{x^{2l} y^{q+1}, x^{2l} y^{-(q+1)}\}$. -/
def dihedralClassTwo (k r : ℕ) (l : Fin (2 ^ (k - 1))) (q : Fin r) :
    ConjClasses (DihedralPresented k r) :=
        ConjClasses.mk (dihedralX k r ^ (2 * l.val) * dihedralY k r ^ (q.val + 1))
/-- Odd-coset conjugacy class $\mathsf{(2r+1)}_l = \{x^{2l+1} y^m \mid 0 \le m \le 2r\}$. -/
def dihedralClassOdd (k r : ℕ) (l : Fin (2 ^ (k - 1))) : ConjClasses (DihedralPresented k r) :=
  ConjClasses.mk (dihedralX k r ^ (2 * l.val + 1))
theorem carrier_dihedralClassOne {k r : ℕ} (l : Fin (2 ^ (k - 1))) : (dihedralClassOne k r
    l).carrier = {dihedralX k r ^ (2 * l.val)} := by
  ext g; rw [dihedralClassOne, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_comm, isConj_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨1, by simp [h]⟩⟩; rintro ⟨c, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk; · exact Subsingleton.elim _ _
  obtain ⟨⟨r', s'⟩, rfl⟩ := (dihedralNormalFormEquiv k r hk).surjective c
  simpa [← zpow_natCast] using dihedralPresented_conj_normalForm k r (2 * l.val) 0 r'.val s'.val
theorem card_dihedralClassOne {k r : ℕ} (l : Fin (2 ^ (k - 1))) : Nat.card (dihedralClassOne k r
    l).carrier = 1 := by
  rw [carrier_dihedralClassOne, Nat.card_coe_set_eq, Set.ncard_singleton]
theorem carrier_dihedralClassTwo {k r : ℕ} (hk : 1 ≤ k) (l : Fin (2 ^ (k - 1))) (q : Fin r) :
    (dihedralClassTwo k r l q).carrier = {dihedralX k r ^ (2 * l.val) * dihedralY k r ^ (q.val +
    1), dihedralX k r ^ (2 * l.val) * (dihedralY k r ^ (q.val + 1))⁻¹} := by
  ext g; rw [dihedralClassTwo, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_comm, isConj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩; obtain ⟨⟨r', s'⟩, hc⟩ := (dihedralNormalFormEquiv k r hk).surjective c
    rw [← hc, dihedralNormalFormEquiv_apply]
    have h := dihedralPresented_conj_normalForm k r (2 * l.val) (q.val + 1) r'.val s'.val
    simp only [even_two, Even.mul_right, ↓reduceIte] at h
    by_cases hr' : Even (r'.val : ℤ)
    · left; simp only [hr', ↓reduceIte] at h
      simpa only [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
        h
    · right; simp only [hr', ↓reduceIte, zpow_neg] at h
      simpa only [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
        h
  · rintro (rfl | rfl); · exact ⟨1, by simp⟩
    refine ⟨dihedralX k r, ?_⟩
    have h := dihedralPresented_conj_normalForm k r (2 * l.val) (q.val + 1) 1 0
    simp only [even_two, Even.mul_right, Int.not_even_one, ↓reduceIte, zpow_one, zpow_zero,
      mul_one, zpow_neg] at h
    simpa only [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using h
theorem card_dihedralClassTwo {k r : ℕ} (hk : 1 ≤ k) (l : Fin (2 ^ (k - 1))) (q : Fin r) :
    Nat.card (dihedralClassTwo k r l q).carrier = 2 := by
  rw [carrier_dihedralClassTwo hk, Nat.card_coe_set_eq]; refine Set.ncard_pair fun heq ↦ ?_
  have heq' : dihedralX k r ^ (2 * (l.val : ℤ)) * dihedralY k r ^ (q.val + 1 : ℤ) = dihedralX k r
    ^ (2 * (l.val : ℤ)) * dihedralY k r ^ (-(q.val + 1 : ℤ)) := by
    simpa only [zpow_neg, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_one] using heq
  have hq := ((dihedralX_zpow_mul_dihedralY_zpow_eq_iff hk _ _ _ _).mp heq').2
  have h2 : ((2 * (q.val + 1) : ℕ) : ZMod (2 * r + 1)) = 0 := by
    push_cast at hq ⊢; linear_combination hq
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
theorem carrier_dihedralClassOdd {k r : ℕ} (hk : 1 ≤ k) (l : Fin (2 ^ (k - 1))) :
    (dihedralClassOdd k r l).carrier = Set.range fun m : Fin (2 * r + 1) ↦ dihedralX k r ^ (2 *
    l.val + 1) * dihedralY k r ^ m.val := by
  ext g; rw [dihedralClassOdd, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_comm, isConj_iff, Set.mem_range]
  have hp : ¬ Even (2 * (l.val : ℤ) + 1) := by simp
  have hmod (z : ℤ) : dihedralY k r ^ z = dihedralY k r ^ (z : ZMod (2 * r + 1)).val := by
    rw [← zmodMulHom_intCast (2 * r + 1) _ (dihedralY_pow k r), ← zmodMulHom_natCast (2 * r + 1)
      _ (dihedralY_pow k r), ZMod.natCast_zmod_val]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩; obtain ⟨⟨r', s'⟩, hc⟩ := (dihedralNormalFormEquiv k r hk).surjective c
    rw [← hc, dihedralNormalFormEquiv_apply]
    have h := dihedralPresented_conj_normalForm k r (2 * l.val + 1) 0 r'.val s'.val
    simp only [hp, ↓reduceIte, zero_sub, neg_zero, zero_add, zpow_zero, mul_one] at h
    let z : ℤ := if Even (r'.val : ℤ) then -(2 * s'.val) else 2 * s'.val
    refine ⟨⟨(z : ZMod (2 * r + 1)).val, ZMod.val_lt _⟩, ?_⟩
    have h' : (dihedralX k r ^ r'.val * dihedralY k r ^ s'.val) * dihedralX k r ^ (2 * l.val + 1)
      * (dihedralX k r ^ r'.val * dihedralY k r ^ s'.val)⁻¹ = dihedralX k r ^ (2 * l.val + 1) *
      dihedralY k r ^ z := by
      by_cases hr' : Even (r'.val : ℤ) <;> simpa [z, hr', ← zpow_natCast] using h
    rw [h', hmod]
  · rintro ⟨m, rfl⟩; refine ⟨dihedralY k r ^ (-((r + 1 : ℤ) * m.val)), ?_⟩
    have h := dihedralPresented_conj_normalForm k r (2 * l.val + 1) 0 0 (-((r + 1 : ℤ) * m.val))
    simp only [hp, Even.zero, ↓reduceIte, zpow_zero, one_mul, mul_one, zero_sub] at h
    have hexp : -(2 * -((r + 1 : ℤ) * m.val)) = ((2 * r + 1 : ℕ) : ℤ) * m.val + m.val := by
      push_cast; ring
    have hy : dihedralY k r ^ (-(2 * -((r + 1 : ℤ) * m.val))) = dihedralY k r ^ m.val := by
      rw [hexp, zpow_add, zpow_mul, zpow_natCast (dihedralY k r) (2 * r + 1), dihedralY_pow,
        one_zpow, one_mul, zpow_natCast]
    rw [hy] at h
    simpa only [← zpow_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
theorem card_dihedralClassOdd {k r : ℕ} (hk : 1 ≤ k) (l : Fin (2 ^ (k - 1))) : Nat.card
    (dihedralClassOdd k r l).carrier = 2 * r + 1 := by
  rw [carrier_dihedralClassOdd hk]
  refine (Nat.card_range_of_injective fun m₁ m₂ h ↦ ?_).trans (Nat.card_fin _)
  simp only [← zpow_natCast] at h
  have hq : ((m₁.val : ℕ) : ZMod (2 * r + 1)) = (m₂.val : ℕ) := by
    simpa only [Int.cast_natCast] using
      ((dihedralX_zpow_mul_dihedralY_zpow_eq_iff hk _ _ _ _).mp h).2
  have hq' := congrArg ZMod.val hq
  rw [ZMod.val_natCast_of_lt m₁.isLt, ZMod.val_natCast_of_lt m₂.isLt] at hq'; exact Fin.ext hq'
/-- Index type for the three families of conjugacy classes of `DihedralPresented k r`. -/
abbrev DihedralClassIndex (k r : ℕ) : Type :=
  Fin (2 ^ (k - 1)) ⊕ (Fin (2 ^ (k - 1)) × Fin r) ⊕ Fin (2 ^ (k - 1))
/-- Map assembling $\mathsf{1}_l$, $\mathsf{2}_{l,q}$, and $\mathsf{(2r+1)}_l$. -/
def dihedralConjClassMap (k r : ℕ) : DihedralClassIndex k r → ConjClasses (DihedralPresented k r)
  | .inl l => dihedralClassOne k r l
  | .inr (.inl (l, q)) => dihedralClassTwo k r l q
  | .inr (.inr l) => dihedralClassOdd k r l
private noncomputable def dihedralElemClassTag {k r : ℕ} (hk : 1 ≤ k) (g : DihedralPresented k r)
    : DihedralClassIndex k r := by
  have := two_pow_split hk; let pm := (dihedralNormalFormEquiv k r hk).symm g
  let l : Fin (2 ^ (k - 1)) := ⟨pm.1.val / 2, by omega⟩
  exact if pm.1.val % 2 = 0 then
    if hm0 : pm.2.val = 0 then .inl l
    else if hmr : pm.2.val ≤ r then .inr (.inl (l, ⟨pm.2.val - 1, by omega⟩))
    else .inr (.inl (l, ⟨2 * r - pm.2.val, by omega⟩))
  else .inr (.inr l)
private theorem dihedralNormalFormEquiv_symm_mk {k r : ℕ} (hk : 1 ≤ k) (p : Fin (2 ^ k)) (q : Fin
    (2 * r + 1)) : (dihedralNormalFormEquiv k r hk).symm (dihedralX k r ^ p.val * dihedralY k r ^
    q.val) = (p, q) :=
  (dihedralNormalFormEquiv k r hk).symm_apply_eq.mpr rfl
/-- Bijection between `DihedralClassIndex k r` and `ConjClasses (DihedralPresented k r)`. -/
noncomputable def dihedralConjClassesEquiv (k r : ℕ) (hk : 1 ≤ k) : DihedralClassIndex k r ≃
    ConjClasses (DihedralPresented k r) := by
  have hpow := two_pow_split hk
  have htag (idx : DihedralClassIndex k r) (g : DihedralPresented k r) (hg : g ∈
    (dihedralConjClassMap k r idx).carrier) : dihedralElemClassTag hk g = idx := by
    rcases idx with l | ⟨⟨l, q⟩ | l⟩
    · rw [dihedralConjClassMap, carrier_dihedralClassOne, Set.mem_singleton_iff] at hg
      have hsymm : (dihedralNormalFormEquiv k r hk).symm g =
          (⟨2 * l.val, by omega⟩, ⟨0, by omega⟩) := by
        simpa [hg] using dihedralNormalFormEquiv_symm_mk (r := r) hk
          ⟨2 * l.val, by omega⟩ ⟨0, by omega⟩
      simp [dihedralElemClassTag, hsymm]
    · have hqlt := q.isLt
      rw [dihedralConjClassMap, carrier_dihedralClassTwo hk] at hg; rcases hg with rfl | rfl
      · have hsymm := dihedralNormalFormEquiv_symm_mk (r := r) hk
          ⟨2 * l.val, by omega⟩ ⟨q.val + 1, by omega⟩
        simp only [dihedralElemClassTag, hsymm]; split_ifs <;> try omega
        exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
      · have hinv : (dihedralY k r ^ (q.val + 1))⁻¹ = dihedralY k r ^ (2 * r - q.val) :=
          inv_eq_of_mul_eq_one_right (by
            rw [← pow_add, show q.val + 1 + (2 * r - q.val) = 2 * r + 1 by omega, dihedralY_pow])
        have hsymm : (dihedralNormalFormEquiv k r hk).symm
            (dihedralX k r ^ (2 * l.val) * (dihedralY k r ^ (q.val + 1))⁻¹) =
            (⟨2 * l.val, by omega⟩, ⟨2 * r - q.val, by omega⟩) := by
          rw [hinv]; exact dihedralNormalFormEquiv_symm_mk (r := r) hk
            ⟨2 * l.val, by omega⟩ ⟨2 * r - q.val, by omega⟩
        simp only [dihedralElemClassTag, hsymm]; split_ifs <;> try omega
        exact congrArg (Sum.inr ∘ Sum.inl)
          (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · rw [dihedralConjClassMap, carrier_dihedralClassOdd hk] at hg; rcases hg with ⟨m, rfl⟩
      have hsymm := dihedralNormalFormEquiv_symm_mk (r := r) hk ⟨2 * l.val + 1, by omega⟩ m
      simp only [dihedralElemClassTag, hsymm]; split_ifs <;> try omega
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  refine Equiv.ofBijective (dihedralConjClassMap k r) ⟨fun c₁ c₂ heq ↦ ?_, fun C ↦ ?_⟩
  · obtain ⟨g, hg⟩ := ConjClasses.exists_rep (dihedralConjClassMap k r c₂)
    have hg2 := ConjClasses.mem_carrier_iff_mk_eq.mpr hg
    exact (htag c₁ g (heq ▸ hg2)).symm.trans (htag c₂ g hg2)
  · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    obtain ⟨⟨p, m⟩, hpm⟩ := (dihedralNormalFormEquiv k r hk).surjective g
    have hg : g = dihedralX k r ^ p.val * dihedralY k r ^ m.val := hpm.symm
    have mem_iff {idx} : g ∈ (dihedralConjClassMap k r idx).carrier ↔ dihedralConjClassMap k r
      idx = ConjClasses.mk g :=
      ConjClasses.mem_carrier_iff_mk_eq.trans eq_comm
    rcases Nat.even_or_odd' p.val with ⟨c, hp | hp⟩
    · by_cases hm0 : m.val = 0
      · exact ⟨.inl ⟨c, by omega⟩, mem_iff.mp (by
          rw [dihedralConjClassMap, carrier_dihedralClassOne]; simp [hg, hp, hm0])⟩
      · by_cases hmr : m.val ≤ r
        · exact ⟨.inr (.inl (⟨c, by omega⟩, ⟨m.val - 1, by omega⟩)), mem_iff.mp (by
            rw [dihedralConjClassMap, carrier_dihedralClassTwo hk]; left
            dsimp only; rw [hg, hp, Nat.sub_add_cancel (by omega)])⟩
        · exact ⟨.inr (.inl (⟨c, by omega⟩, ⟨2 * r - m.val, by omega⟩)), mem_iff.mp (by
            rw [dihedralConjClassMap, carrier_dihedralClassTwo hk]; right
            rw [Set.mem_singleton_iff]; dsimp only
            rw [hg, hp, inv_eq_of_mul_eq_one_right (by
              rw [← pow_add, show 2 * r - m.val + 1 + m.val = 2 * r + 1 by omega, dihedralY_pow] :
              dihedralY k r ^ (2 * r - m.val + 1) * dihedralY k r ^ m.val = 1)])⟩
    · exact ⟨.inr (.inr ⟨c, by omega⟩), mem_iff.mp (by
        rw [dihedralConjClassMap, carrier_dihedralClassOdd hk]; exact ⟨m, by dsimp; rw [hg, hp]⟩)⟩
theorem card_conjClasses_dihedralPresented (k r : ℕ) (hk : 1 ≤ k) : Nat.card (ConjClasses
    (DihedralPresented k r)) = 2 ^ (k - 1) * (r + 2) := by
  rw [← Nat.card_congr (dihedralConjClassesEquiv k r hk)]
  simp only [DihedralClassIndex, Nat.card_sum, Nat.card_prod, Nat.card_fin]; ring

/-! ### Irreducible Representations and Character Table of `D_{2^k(2r+1)}` -/
private noncomputable def dihedralAlphaChar (k r j : ℕ) : DihedralPresented k r →* ℂˣ :=
  dihedralPresentedLift (Units.mk0 (zeta (2 ^ k) ^ j) (pow_ne_zero j (zeta_ne_zero _))) 1
    (Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← pow_mul, mul_comm j (2 ^ k), pow_mul, zeta_pow_self, one_pow])) (one_pow _) (by simp)
/-- One-dimensional representation $\alpha_j$ of `DihedralPresented k r`. -/
noncomputable def dihedralAlpha (k r j : ℕ) : Representation ℂ (DihedralPresented k r) ℂ where
  toFun g := (dihedralAlphaChar k r j g : ℂ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := LinearMap.ext fun z ↦ by
    simp only [map_mul, Units.val_mul, Module.End.mul_eq_comp, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.comp_apply, smul_eq_mul]; ring
@[simp] theorem dihedralAlpha_x (k r j : ℕ) (z : ℂ) : dihedralAlpha k r j (dihedralX k r) z =
    zeta (2 ^ k) ^ j * z := by
  simp [dihedralAlpha, dihedralAlphaChar]
@[simp] theorem dihedralAlpha_y (k r j : ℕ) (z : ℂ) :
    dihedralAlpha k r j (dihedralY k r) z = z := by simp [dihedralAlpha, dihedralAlphaChar]
instance isIrreducible_dihedralAlpha (k r j : ℕ) : (dihedralAlpha k r j).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)
theorem character_dihedralAlpha_normalForm (k r j p q : ℕ) : (dihedralAlpha k r j).character
    (dihedralX k r ^ p * dihedralY k r ^ q) = zeta (2 ^ k) ^ (p * j) := by
  rw [← mul_comm j p, pow_mul]; simp [Representation.character, dihedralAlpha, dihedralAlphaChar]
/-- Unitary generator matrix for $x$ in $\varrho_{t,s}$. -/
noncomputable def dihedralRhoMatrixX (k t s : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  zeta (2 ^ k) ^ s • Matrix.of ![![0, 1], ![(-1 : ℂ) ^ t, 0]]
theorem dihedralRhoMatrixX_def (k t s : ℕ) :
    dihedralRhoMatrixX k t s = zeta (2 ^ k) ^ s • Matrix.of ![![0, 1], ![(-1 : ℂ) ^ t, 0]] := by
  rfl
/-- Unitary generator matrix for $y$ in $\varrho_{t,s}$. -/
noncomputable def dihedralRhoMatrixY (r t : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![zeta (2 * r + 1) ^ t, (zeta (2 * r + 1) ^ t)⁻¹]
theorem dihedralRhoMatrixY_def (r t : ℕ) :
    dihedralRhoMatrixY r t =
      Matrix.diagonal ![zeta (2 * r + 1) ^ t, (zeta (2 * r + 1) ^ t)⁻¹] := by
  rfl
private theorem dihedralRhoMatrixX_sq (k t s : ℕ) : dihedralRhoMatrixX k t s ^ 2 = ((-1 : ℂ) ^ t
    * zeta (2 ^ k) ^ (2 * s)) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, dihedralRhoMatrixX, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private theorem dihedralRhoMatrixX_mem_unitary (k t s : ℕ) : dihedralRhoMatrixX k t s ∈ U2 := by
  rw [Matrix.mem_unitaryGroup_iff]; have hz := mul_conj_zeta_pow (2 ^ k) s
  have h11 : zeta (2 ^ k) ^ s * (-1 : ℂ) ^ t * ((starRingEnd ℂ) (zeta (2 ^ k)) ^ s * (-1 : ℂ) ^
    t) = 1 := by
    trans (zeta (2 ^ k) ^ s * (starRingEnd ℂ) (zeta (2 ^ k)) ^ s) * ((-1 : ℂ) ^ t * (-1) ^ t)
    · ring
    · rw [hz, neg_one_pow_mul_self, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dihedralRhoMatrixX, Matrix.mul_apply, Fin.sum_univ_two, hz, h11]
private theorem dihedralRhoMatrixY_mem_unitary (r t : ℕ) : dihedralRhoMatrixY r t ∈ U2 := by
  rw [Matrix.mem_unitaryGroup_iff]; have hz := mul_conj_zeta_pow (2 * r + 1) t
  have hzi : (zeta (2 * r + 1) ^ t)⁻¹ * ((starRingEnd ℂ) (zeta (2 * r + 1)) ^ t)⁻¹ = 1 := by
    rw [← mul_inv, hz, inv_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dihedralRhoMatrixY, Matrix.mul_apply, Fin.sum_univ_two, hz, hzi]
/-- Unitary homomorphism $D_{2^k(2r+1)} \to U(2)$ underlying $\varrho_{t,s}$ for $2 \le k$. -/
noncomputable def dihedralRhoUnitary (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) : DihedralPresented k r →*
    Matrix.unitaryGroup (Fin 2) ℂ := by
  let ux : U2 := ⟨dihedralRhoMatrixX k t s, dihedralRhoMatrixX_mem_unitary k t s⟩
  let uy : U2 := ⟨dihedralRhoMatrixY r t, dihedralRhoMatrixY_mem_unitary r t⟩
  refine dihedralPresentedLift ux uy (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)
  · have hk' := (two_pow_split (k := k) (by omega)).symm
    have h2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      simpa [Nat.sub_sub] using (two_pow_split (k := k - 1) (by omega)).symm
    have hev : ((-1 : ℂ) ^ t) ^ (2 ^ (k - 1)) = 1 := by
      rw [h2, ← pow_mul, mul_left_comm, neg_one_pow_two_mul]
    have hz : (zeta (2 ^ k) ^ (2 * s)) ^ (2 ^ (k - 1)) = 1 := by
      rw [← pow_mul, mul_right_comm, ← hk', pow_mul, zeta_pow_self, one_pow]
    rw [coe_unitary_pow, Submonoid.coe_one, hk', pow_mul]
    change (dihedralRhoMatrixX k t s ^ 2) ^ (2 ^ (k - 1)) = 1
    rw [dihedralRhoMatrixX_sq, smul_pow, mul_pow, hev, hz, one_mul, one_pow, one_smul]
  · have hz : (zeta (2 * r + 1) ^ t) ^ (2 * r + 1) = 1 := by
      rw [← pow_mul, mul_comm t (2 * r + 1), pow_mul, zeta_pow_self, one_pow]
    rw [coe_unitary_pow, Submonoid.coe_one]; ext i j
    fin_cases i <;> fin_cases j <;> simp [uy, dihedralRhoMatrixY, Matrix.diagonal_pow, hz]
  · have hinv : (ux⁻¹ : U2).1 = star ux.1 := rfl; have hiy : (uy⁻¹ : U2).1 = star uy.1 := rfl
    have hz := mul_conj_zeta_pow (2 ^ k) s
    have e00 : zeta (2 ^ k) ^ s * (zeta (2 * r + 1) ^ t)⁻¹ * (starRingEnd ℂ) (zeta (2 ^ k)) ^ s =
      (zeta (2 * r + 1) ^ t)⁻¹ := by
      trans (zeta (2 ^ k) ^ s * (starRingEnd ℂ) (zeta (2 ^ k)) ^ s) * (zeta (2 * r + 1) ^ t)⁻¹
      · ring
      · rw [hz, one_mul]
    have e11 : zeta (2 ^ k) ^ s * (-1 : ℂ) ^ t * zeta (2 * r + 1) ^ t * ((starRingEnd ℂ) (zeta (2
      ^ k)) ^ s * (-1 : ℂ) ^ t) = zeta (2 * r + 1) ^ t := by
      trans (zeta (2 ^ k) ^ s * (starRingEnd ℂ) (zeta (2 ^ k)) ^ s) * ((-1 : ℂ) ^ t * (-1) ^ t) *
        zeta (2 * r + 1) ^ t
      · ring
      · rw [hz, neg_one_pow_mul_self, mul_one, one_mul]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hinv, hiy]; ext i j; fin_cases i <;> fin_cases j
      <;>
      simp [ux, uy, dihedralRhoMatrixX, dihedralRhoMatrixY, Matrix.vecMul, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, star_zeta, inv_pow, e00, e11]
/-- Two-dimensional representation $\varrho_{t,s}$ of `DihedralPresented k r` for $2 \le k$. -/
noncomputable def dihedralRho (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) : Representation ℂ
    (DihedralPresented k r) (Fin 2 → ℂ) where
  toFun g := (dihedralRhoUnitary k r hk t s g : Mat2).toLin'
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := by simp [Module.End.mul_eq_comp, Matrix.toLin'_mul]
theorem dihedralRho_apply (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) (g : DihedralPresented k r)
    (v : Fin 2 → ℂ) :
    dihedralRho k r hk t s g v =
      (dihedralRhoUnitary k r hk t s g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v := by
  rfl
@[simp] theorem dihedralRho_x_matrix (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) :
    (dihedralRhoUnitary k r hk t s (dihedralX k r) : Matrix (Fin 2) (Fin 2) ℂ) =
      dihedralRhoMatrixX k t s := by simp [dihedralRhoUnitary]
@[simp] theorem dihedralRho_y_matrix (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) :
    (dihedralRhoUnitary k r hk t s (dihedralY k r) : Matrix (Fin 2) (Fin 2) ℂ) =
      dihedralRhoMatrixY r t := by simp [dihedralRhoUnitary]
theorem dihedralRho_two_zero_mem_su2 (r : ℕ) (g : DihedralPresented 2 r) : (dihedralRhoUnitary 2
    r le_rfl 1 0 g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    (dihedralRhoUnitary 2 r le_rfl 1 0 g : Matrix (Fin 2) (Fin 2) ℂ) =
    ((dihedralPresentedTwoEquivBinaryDihedral r g : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  let ψ (h : DihedralPresented 2 r) : SU2 := dihedralPresentedTwoEquivBinaryDihedral r h
  have heq (h : DihedralPresented 2 r) : (dihedralRhoUnitary 2 r le_rfl 1 0 h : Mat2) =
      (ψ h : Mat2) := by
    let φ₂ : DihedralPresented 2 r →* U2 :=
      { toFun := fun h ↦ ⟨(ψ h : Mat2), (ψ h).2.1⟩
        map_one' := Subtype.ext (by simp [ψ]), map_mul' := fun a b ↦ Subtype.ext (by simp [ψ]) }
    suffices dihedralRhoUnitary 2 r le_rfl 1 0 = φ₂ from
      congrArg Subtype.val (DFunLike.congr_fun this h)
    refine dihedralPresented_hom_ext (Subtype.ext ?_) (Subtype.ext ?_)
    · have hx : (φ₂ (dihedralX 2 r) : Mat2) = ((SU2.binaryDihedralHom (2 * r + 1)
        (QuaternionGroup.xa 0) : SU2) : Mat2) := by
        simp [φ₂, ψ, dihedralPresentedTwoEquivBinaryDihedral,
          dihedralPresentedTwoEquivQuaternion]
      rw [dihedralRho_x_matrix, hx, SU2.binaryDihedralHom_xa, AddChar.map_zero_eq_one, map_one,
        mul_one, SU2.coe_weylElement_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [dihedralRhoMatrixX]
    · have hy : (φ₂ (dihedralY 2 r) : Mat2) = ((SU2.binaryDihedralHom (2 * r + 1)
        (QuaternionGroup.a 2) : SU2) : Mat2) := by
        simp [φ₂, ψ, dihedralPresentedTwoEquivBinaryDihedral,
          dihedralPresentedTwoEquivQuaternion]
      have hz : Complex.exp (↑Real.pi * Complex.I / (2 * (r : ℂ) + 1)) ^ 2 =
          zeta (2 * r + 1) := by
        rw [sq, ← Complex.exp_add, zeta]; push_cast; congr 1; ring
      have hzi : Complex.exp (-(↑Real.pi * Complex.I / (2 * (r : ℂ) + 1))) ^ 2 =
          (zeta (2 * r + 1))⁻¹ := by rw [Complex.exp_neg, inv_pow, hz]
      rw [dihedralRho_y_matrix, hy, show (2 : ZMod (2 * (2 * r + 1))) = ((2 : ℕ) : ZMod (2 * (2 *
        r + 1))) from rfl, ← SU2.binaryDihedralRotation_pow, sq (SU2.binaryDihedralRotation _),
        Submonoid.coe_mul, ← sq, SU2.coe_binaryDihedralRotation, Matrix.diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp [dihedralRhoMatrixY, hz, hzi]
  exact ⟨⟨(dihedralRhoUnitary 2 r le_rfl 1 0 g).2, heq g ▸ (ψ g).2.2⟩, heq g⟩
private theorem dihedralRhoUnitary_x_even (k r : ℕ) (hk : 2 ≤ k) (t s l : ℕ) :
    (dihedralRhoUnitary k r hk t s (dihedralX k r ^ (2 * l)) : Mat2) = ((-1 : ℂ) ^ (t * l) * zeta
    (2 ^ k) ^ (2 * l * s)) • 1 := by
  rw [map_pow, coe_unitary_pow, dihedralRho_x_matrix, pow_mul, dihedralRhoMatrixX_sq, smul_pow,
    one_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * s * l = 2 * l * s by ring]
private theorem dihedralRhoUnitary_x_odd (k r : ℕ) (hk : 2 ≤ k) (t s l : ℕ) : (dihedralRhoUnitary
    k r hk t s (dihedralX k r ^ (2 * l + 1)) : Mat2) = zeta (2 ^ k) ^ ((2 * l + 1) * s) •
    Matrix.of ![![0, (-1 : ℂ) ^ (t * l)], ![(-1 : ℂ) ^ (t * (l + 1)), 0]] := by
  rw [pow_succ, map_mul, Submonoid.coe_mul, dihedralRhoUnitary_x_even, dihedralRho_x_matrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dihedralRhoMatrixX, Matrix.mul_apply, add_mul, pow_add, mul_add] <;> ring
private theorem dihedralRhoUnitary_y_pow (k r : ℕ) (hk : 2 ≤ k) (t s q : ℕ) : (dihedralRhoUnitary
    k r hk t s (dihedralY k r ^ q) : Mat2) = Matrix.diagonal ![zeta (2 * r + 1) ^ (t * q), (zeta
    (2 * r + 1) ^ (t * q))⁻¹] := by
  rw [map_pow, coe_unitary_pow, dihedralRho_y_matrix, dihedralRhoMatrixY, Matrix.diagonal_pow]
  congr 1; ext i; fin_cases i <;> simp [← pow_mul, inv_pow]
private theorem zeta_even_shift_half {k : ℕ} (hk : 1 ≤ k) (l a : ℕ) : zeta (2 ^ k) ^ (2 * l * (2
    ^ (k - 1) + a)) = zeta (2 ^ k) ^ (2 * l * a) := by
  rw [show 2 * l * (2 ^ (k - 1) + a) = 2 ^ k * l + 2 * l * a by
    linarith [congrArg (l * ·) (two_pow_split hk)], pow_add, pow_mul, zeta_pow_self, one_pow,
    one_mul]
private theorem zeta_even_shift_quarter {k : ℕ} (hk : 2 ≤ k) (l a : ℕ) : zeta (2 ^ k) ^ (2 * l *
    (2 ^ (k - 2) + a)) = (-1 : ℂ) ^ l * zeta (2 ^ k) ^ (2 * l * a) := by
  have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    simpa [Nat.sub_sub] using two_pow_split (k := k - 1) (by omega)
  rw [show 2 * l * (2 ^ (k - 2) + a) = 2 ^ (k - 1) * l + 2 * l * a by
    linarith [congrArg (l * ·) h2k2], pow_add, pow_mul, zeta_pow_half (by omega)]
private theorem zeta_odd_shift_half {k : ℕ} (hk : 1 ≤ k) (l a : ℕ) : zeta (2 ^ k) ^ ((2 * l + 1)
    * (2 ^ (k - 1) + a)) = -zeta (2 ^ k) ^ ((2 * l + 1) * a) := by
  rw [show (2 * l + 1) * (2 ^ (k - 1) + a) = 2 ^ (k - 1) * (2 * l + 1) + (2 * l + 1) * a by ring,
    pow_add, pow_mul, zeta_pow_half hk, pow_add, neg_one_pow_two_mul, pow_one, one_mul,
    neg_one_mul]
theorem dihedralRho_small {k r : ℕ} (hk : 3 ≤ k) : Function.Injective (dihedralRho k r (by omega)
    1 1) ∧ ∀ g : DihedralPresented k r, g ≠ 1 → ∀ v : Fin 2 → ℂ, v ≠ 0 → dihedralRho k r (by
    omega) 1 1 g v ≠ v := by
  have hsmall (g : DihedralPresented k r) (hne : g ≠ 1) (v : Fin 2 → ℂ) (hv : v ≠ 0) (heig :
    dihedralRho k r (by omega) 1 1 g v = v) : False := by
    let A : Mat2 := (dihedralRhoUnitary k r (by omega) 1 1 g).1
    have hAv : A.mulVec v = v := heig
    obtain ⟨⟨p, q⟩, hpq⟩ := (dihedralNormalFormEquiv k r (by omega)).surjective g
    have hpow2 := two_pow_split (k := k) (by omega)
    have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
      simpa [Nat.sub_sub] using two_pow_split (k := k - 1) (by omega)
    let b : ℂ := zeta (2 * r + 1) ^ q.val
    rcases Nat.even_or_odd' p.val with ⟨l, hp_eq | hp_eq⟩
    · let w : ℂ := (-1 : ℂ) ^ l * zeta (2 ^ k) ^ (2 * l)
      have hA : A = w • Matrix.diagonal ![b, b⁻¹] := by
        dsimp [A, w, b]; rw [← hpq, dihedralNormalFormEquiv_apply]; dsimp only
        rw [hp_eq, map_mul, Submonoid.coe_mul, dihedralRhoUnitary_x_even,
          dihedralRhoUnitary_y_pow]; simp
      have heigen : w * b = 1 ∨ w * b⁻¹ = 1 := by
        by_contra! hh; refine hv (funext fun i ↦ ?_); fin_cases i <;> dsimp
        · have h0 : w * b * v 0 = v 0 := by
            simpa [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 0
          exact mul_left_cancel₀ (sub_ne_zero.mpr hh.1) (by rw [mul_zero]; linear_combination h0)
        · have h1 : w * b⁻¹ * v 1 = v 1 := by
            simpa [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 1
          exact mul_left_cancel₀ (sub_ne_zero.mpr hh.2) (by rw [mul_zero]; linear_combination h1)
      have hwp : w ^ (2 * r + 1) = 1 := by
        have hb1 : b ^ (2 * r + 1) = 1 := by
          dsimp [b]; rw [← pow_mul, mul_comm q.val, pow_mul, zeta_pow_self, one_pow]
        rcases heigen with h | h <;>
          simpa [mul_pow, inv_pow, hb1] using congrArg (· ^ (2 * r + 1)) h
      have hw_eq : w = zeta (2 ^ k) ^ (2 * l * (2 ^ (k - 2) + 1)) := by
        simpa [w] using (zeta_even_shift_quarter (by omega) l 1).symm
      rw [hw_eq, ← pow_mul, show 2 * l * (2 ^ (k - 2) + 1) * (2 * r + 1) =
        2 * ((2 ^ (k - 2) + 1) * ((2 * r + 1) * l)) by ring] at hwp
      have hdvd := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp
        (hpow2.symm ▸ (isPrimitiveRoot_zeta (Nat.two_pow_pos k)).dvd_of_pow_eq_one _ hwp)
      have hodd : ¬ 2 ∣ 2 ^ (k - 2) + 1 := by
        have : 2 ∣ 2 ^ (k - 2) := dvd_pow_self 2 (by omega); omega
      have hc1 : Nat.Coprime (2 ^ (k - 1)) (2 ^ (k - 2) + 1) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).pow_left _
      have hc2 : Nat.Coprime (2 ^ (k - 1)) (2 * r + 1) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).pow_left _
      have hl0 : l = 0 := Nat.eq_zero_of_dvd_of_lt
        (hc2.dvd_of_dvd_mul_left (hc1.dvd_of_dvd_mul_left hdvd)) (by omega)
      have hw1 : w = 1 := by simp [w, hl0]
      rw [hw1, one_mul, one_mul, inv_eq_one] at heigen
      have hq0 : q.val = 0 := Nat.eq_zero_of_dvd_of_lt
        ((isPrimitiveRoot_zeta (by omega)).dvd_of_pow_eq_one _ (heigen.elim id id)) q.isLt
      exact hne (by rw [← hpq]; simp [dihedralNormalFormEquiv_apply, hp_eq, hl0, hq0])
    · let c : ℂ := zeta (2 ^ k) ^ (2 * l + 1) * (-1 : ℂ) ^ l
      have hA : A = (dihedralRhoUnitary k r (by omega) 1 1 (dihedralX k r ^ (2 * l + 1))).1 *
          (dihedralRhoUnitary k r (by omega) 1 1 (dihedralY k r ^ q.val)).1 := by
        dsimp [A]; rw [← hpq, dihedralNormalFormEquiv_apply]; dsimp only
        rw [hp_eq, map_mul, Submonoid.coe_mul]
      have h00 : A 0 0 = 0 := by rw [hA, dihedralRhoUnitary_x_odd, dihedralRhoUnitary_y_pow]; simp
      have h11 : A 1 1 = 0 := by rw [hA, dihedralRhoUnitary_x_odd, dihedralRhoUnitary_y_pow]; simp
      have h01 : A 0 1 = c * b⁻¹ := by
        rw [hA, dihedralRhoUnitary_x_odd, dihedralRhoUnitary_y_pow]; simp [c, b, mul_assoc]
      have h10 : A 1 0 = -(c * b) := by
        rw [hA, dihedralRhoUnitary_x_odd, dihedralRhoUnitary_y_pow]; simp [c, b, pow_succ]
      have e0 : c * b⁻¹ * v 1 = v 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01] using congrFun hAv 0
      have e1 : -(c * b) * v 0 = v 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] using congrFun hAv 1
      have hv1 : v 1 ≠ 0 := fun h10 ↦ hv (funext fun i ↦ by
        fin_cases i <;> dsimp; · simpa [h10] using e0.symm
        exact h10)
      rw [← e0] at e1
      have hcomb : (c ^ 2 * (b * b⁻¹) + 1) * v 1 = 0 := by linear_combination -e1
      rw [mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero _)), mul_one] at hcomb
      have hc2 : c ^ 2 = -1 := by linear_combination (mul_eq_zero.mp hcomb).resolve_right hv1
      have hc2_eq : c ^ 2 = zeta (2 ^ k) ^ (2 * (2 * l + 1)) := by
        dsimp [c]; rw [mul_pow, ← pow_mul, mul_comm (2 * l + 1) 2, sq ((-1 : ℂ) ^ l),
          neg_one_pow_mul_self, mul_one]
      have hc2_pow : (c ^ 2) ^ (2 ^ (k - 2)) = -1 := by
        rw [hc2_eq, ← pow_mul, show 2 * (2 * l + 1) * 2 ^ (k - 2) = 2 ^ (k - 1) * (2 * l + 1) by
          linarith [congrArg ((2 * l + 1) * ·) h2k2], pow_mul, zeta_pow_half (by omega), pow_add,
          neg_one_pow_two_mul, pow_one, one_mul]
      have hrhs : (-1 : ℂ) ^ (2 ^ (k - 2)) = 1 := by
        rw [← two_pow_split (k := k - 2) (by omega), neg_one_pow_two_mul]
      rw [hc2, hrhs] at hc2_pow; norm_num at hc2_pow
  refine ⟨(injective_iff_map_eq_one _).mpr fun g hg ↦ ?_, hsmall⟩; by_contra hne
  exact hsmall g hne ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0))
    (by simpa [Module.End.one_eq_id] using DFunLike.congr_fun hg ![1, 0])
theorem character_dihedralRho_x_even (k r : ℕ) (hk : 2 ≤ k) (t s l : ℕ) : (dihedralRho k r hk t
    s).character (dihedralX k r ^ (2 * l)) = (-1 : ℂ) ^ (t * l) * 2 * zeta (2 ^ k) ^ (2 * l * s)
    := by
  rw [Representation.character, dihedralRho, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace_toLin'_eq, dihedralRhoUnitary_x_even, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]; ring
theorem character_dihedralRho_x_odd_mul_y (k r : ℕ) (hk : 2 ≤ k) (t s l q : ℕ) : (dihedralRho k r
    hk t s).character (dihedralX k r ^ (2 * l + 1) * dihedralY k r ^ q) = 0 := by
  rw [Representation.character, dihedralRho, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace_toLin'_eq, map_mul, Submonoid.coe_mul, dihedralRhoUnitary_x_odd,
    dihedralRhoUnitary_y_pow, Matrix.trace_fin_two]; simp [Matrix.mul_apply]
theorem character_dihedralRho_x_odd (k r : ℕ) (hk : 2 ≤ k) (t s l : ℕ) : (dihedralRho k r hk t
    s).character (dihedralX k r ^ (2 * l + 1)) = 0 := by
  simpa using character_dihedralRho_x_odd_mul_y k r hk t s l 0
theorem character_dihedralRho_x_even_mul_y (k r : ℕ) (hk : 2 ≤ k) (t s l q : ℕ) : (dihedralRho k
    r hk t s).character (dihedralX k r ^ (2 * l) * dihedralY k r ^ q) = (-1 : ℂ) ^ (t * l) * zeta
    (2 ^ k) ^ (2 * l * s) * (zeta (2 * r + 1) ^ (t * q) + (zeta (2 * r + 1) ^ (t * q))⁻¹) := by
  rw [Representation.character, dihedralRho, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace_toLin'_eq, map_mul, Submonoid.coe_mul, dihedralRhoUnitary_x_even,
    dihedralRhoUnitary_y_pow, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_fin_two]; simp
private theorem characterPairing_dihedralRho_aux (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) :
    characterPairing (ofCharacter (dihedralRho k r hk t s)) (ofCharacter (dihedralRho k r hk t
    s)) = ((2 * r + 1 : ℕ) : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ∑ q ∈ Finset.range (2 * r + 1), (2 + zeta (2 * r
    + 1) ^ (2 * t * q) + (zeta (2 * r + 1) ^ (2 * t * q))⁻¹)) := by
  rw [characterPairing_ofCharacter]
  let χ := (dihedralRho k r hk t s).character
  have hunit (g : DihedralPresented k r) : χ g⁻¹ = star (χ g) := by
    dsimp only [χ]; rw [Representation.character, Representation.character, dihedralRho,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, map_inv]
    change ((dihedralRhoUnitary k r hk t s g)⁻¹ : U2).1.trace = _
    have hinv : ((dihedralRhoUnitary k r hk t s g)⁻¹ : U2).1 =
        star (dihedralRhoUnitary k r hk t s g).1 := rfl
    rw [hinv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  let nf := dihedralNormalFormEquiv k r (by omega)
  change _ * ∑ g, χ g * χ g⁻¹ = _; simp_rw [hunit, ← Equiv.sum_comp nf, Fintype.sum_prod_type]
  have hpow2 := (two_pow_split (k := k) (by omega)).symm
  let ep : Fin (2 ^ (k - 1)) × Fin 2 ≃ Fin (2 ^ k) :=
    { toFun := fun ⟨l, b⟩ ↦ ⟨2 * l.val + b.val, by omega⟩
      invFun := fun p ↦ ⟨⟨p.val / 2, by omega⟩, ⟨p.val % 2, Nat.mod_lt _ (by omega)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> (dsimp; omega)
      right_inv := fun _ ↦ by ext; dsimp; omega }
  rw [← Equiv.sum_comp ep, Fintype.sum_prod_type]
  have hinner (l : Fin (2 ^ (k - 1))) : ∑ b : Fin 2, ∑ q : Fin (2 * r + 1), χ (nf (ep (l, b), q))
    * star (χ (nf (ep (l, b), q))) = ∑ q ∈ Finset.range (2 * r + 1), (2 + zeta (2 * r + 1) ^ (2 *
    t * q) + (zeta (2 * r + 1) ^ (2 * t * q))⁻¹) := by
    have hodd : ∑ q : Fin (2 * r + 1), χ (nf (ep (l, 1), q)) * star (χ (nf (ep (l, 1), q))) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        change χ (dihedralX k r ^ (2 * l.val + 1) * dihedralY k r ^ q.val) * _ = 0
        dsimp [χ]; rw [character_dihedralRho_x_odd_mul_y, zero_mul]
    rw [Fin.sum_univ_two, hodd, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hep0 : (ep (l, 0)).val = 2 * l.val := Nat.add_zero _
    dsimp [χ, nf]; rw [dihedralNormalFormEquiv_apply, hep0, character_dihedralRho_x_even_mul_y]
    let a : ℂ := (-1 : ℂ) ^ (t * l.val); let z : ℂ := zeta (2 ^ k) ^ (2 * l.val * s)
    let u : ℂ := zeta (2 * r + 1) ^ (t * q.val)
    have hz0 : z ≠ 0 := pow_ne_zero _ (zeta_ne_zero _)
    have hu0 : u ≠ 0 := pow_ne_zero _ (zeta_ne_zero _)
    have hsa : star a = a := by simp [a, star_pow]
    have hsz : star z = z⁻¹ := by simp [z, star_pow, conj_zeta, inv_pow]
    have hsu : star u = u⁻¹ := by simp [u, star_pow, conj_zeta, inv_pow]
    change (a * z * (u + u⁻¹)) * star (a * z * (u + u⁻¹)) = _
    simp only [star_mul', star_add, star_inv₀, hsa, hsz, hsu, inv_inv]
    trans (a * a) * (z * z⁻¹) * ((u + u⁻¹) * (u⁻¹ + u)); · ring
    rw [neg_one_pow_mul_self, mul_inv_cancel₀ hz0, one_mul, one_mul,
      show (u + u⁻¹) * (u⁻¹ + u) = 2 + u ^ 2 + (u ^ 2)⁻¹ by field_simp [hu0]; ring]
    dsimp [u]; rw [← pow_mul, show t * q.val * 2 = 2 * t * q.val by ring]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [card_dihedralPresented k r (by omega), hpow2]
  have h2pos : (2 ^ (k - 1) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrpos : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [h2pos, hrpos]
theorem characterPairing_dihedralRho_self_of_not_dvd {k r : ℕ} (hk : 2 ≤ k) {t : ℕ} (s : ℕ) (ht :
    ¬ 2 * r + 1 ∣ t) : characterPairing (ofCharacter (dihedralRho k r hk t s)) (ofCharacter
    (dihedralRho k r hk t s)) = 1 := by
  rw [characterPairing_dihedralRho_aux]
  have hcop : Nat.Coprime 2 (2 * r + 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hsum1 := sum_zeta_pow_mul_of_not_dvd (by omega : 0 < 2 * r + 1)
    (fun hdvd : 2 * r + 1 ∣ 2 * t ↦ ht (hcop.symm.dvd_of_dvd_mul_left hdvd))
  have hsum2 : ∑ q ∈ Finset.range (2 * r + 1), (zeta (2 * r + 1) ^ (2 * t * q))⁻¹ = 0 := by
    simpa only [map_sum, map_zero, map_pow, conj_zeta, inv_pow] using
      congrArg (starRingEnd ℂ) hsum1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum2, add_zero, add_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrpos : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hrpos]
theorem characterPairing_dihedralRho_self_zero (k r : ℕ) (hk : 2 ≤ k) (s : ℕ) : characterPairing
    (ofCharacter (dihedralRho k r hk 0 s)) (ofCharacter (dihedralRho k r hk 0 s)) = 2 := by
  rw [characterPairing_dihedralRho_aux]
  have hrpos : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mul_zero, zero_mul, pow_zero, inv_one, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]; field_simp [hrpos]; ring
theorem isIrreducible_dihedralRho {k r : ℕ} (hk : 2 ≤ k) {t : ℕ} (s : ℕ) (ht : ¬ 2 * r + 1 ∣ t) :
    (dihedralRho k r hk t s).IsIrreducible := by
  have : NeZero (Nat.card (DihedralPresented k r) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (by rw [card_dihedralPresented k r (by omega)]; positivity)⟩
  let _ : Invertible (Nat.card (DihedralPresented k r) : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have hpair := characterPairing_dihedralRho_self_of_not_dvd hk s ht
  rw [characterPairing_ofCharacter_eq_finrank] at hpair
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (by exact_mod_cast hpair)
private theorem character_eq_of_normalForm {k r : ℕ} (hk : 1 ≤ k) {f₁ f₂ : DihedralPresented k r
    → ℂ} (heven : ∀ l q : ℕ, f₁ (dihedralX k r ^ (2 * l) * dihedralY k r ^ q) = f₂ (dihedralX k r
    ^ (2 * l) * dihedralY k r ^ q)) (hodd : ∀ l q : ℕ, f₁ (dihedralX k r ^ (2 * l + 1) *
    dihedralY k r ^ q) = f₂ (dihedralX k r ^ (2 * l + 1) * dihedralY k r ^ q)) : f₁ = f₂ := by
  ext g; obtain ⟨⟨p, q⟩, rfl⟩ := (dihedralNormalFormEquiv k r hk).surjective g
  rcases Nat.even_or_odd' p.val with ⟨l, hp | hp⟩ <;>
    [simpa [dihedralNormalFormEquiv_apply, hp] using heven l q.val;
     simpa [dihedralNormalFormEquiv_apply, hp] using hodd l q.val]
theorem dihedralRho_zero_equiv (k r : ℕ) (hk : 2 ≤ k) (s : ℕ) : Nonempty ((dihedralRho k r hk 0
    s).Equiv ((dihedralAlpha k r s).prod (dihedralAlpha k r (2 ^ (k - 1) + s)))) := by
  apply Representation.nonempty_equiv_of_character_eq
  refine character_eq_of_normalForm (by omega) (fun l q ↦ ?_) (fun l q ↦ ?_)
  · rw [character_dihedralRho_x_even_mul_y, Representation.char_prod,
      character_dihedralAlpha_normalForm, character_dihedralAlpha_normalForm,
      zeta_even_shift_half (by omega)]; simp; ring
  · rw [character_dihedralRho_x_odd_mul_y, Representation.char_prod,
      character_dihedralAlpha_normalForm, character_dihedralAlpha_normalForm, zeta_odd_shift_half
      (by omega)]; ring
theorem dihedralRho_oddOrder_equiv (k r : ℕ) (hk : 2 ≤ k) (s : ℕ) : Nonempty ((dihedralRho k r hk
    (2 * r + 1) s).Equiv ((dihedralAlpha k r (2 ^ (k - 2) + s)).prod (dihedralAlpha k r (2 ^ (k -
    1) + 2 ^ (k - 2) + s)))) := by
  apply Representation.nonempty_equiv_of_character_eq
  refine character_eq_of_normalForm (by omega) (fun l q ↦ ?_) (fun l q ↦ ?_)
  · rw [character_dihedralRho_x_even_mul_y, Representation.char_prod,
      character_dihedralAlpha_normalForm, character_dihedralAlpha_normalForm, add_assoc,
      zeta_even_shift_half (by omega), zeta_even_shift_quarter hk]
    have hy : zeta (2 * r + 1) ^ ((2 * r + 1) * q) = 1 := by rw [pow_mul, zeta_pow_self, one_pow]
    have hneg : (-1 : ℂ) ^ ((2 * r + 1) * l) = (-1 : ℂ) ^ l := by
      rw [add_mul, one_mul, mul_assoc, pow_add, neg_one_pow_two_mul, one_mul]
    rw [hy, inv_one, hneg]; ring
  · rw [character_dihedralRho_x_odd_mul_y, Representation.char_prod,
      character_dihedralAlpha_normalForm, character_dihedralAlpha_normalForm, add_assoc,
      zeta_odd_shift_half (by omega)]; ring
theorem dihedralRho_add_halfPow_equiv (k r : ℕ) (hk : 2 ≤ k) (t s : ℕ) : Nonempty ((dihedralRho k
    r hk t s).Equiv (dihedralRho k r hk t (2 ^ (k - 1) + s))) := by
  apply Representation.nonempty_equiv_of_character_eq
  refine character_eq_of_normalForm (by omega) (fun l q ↦ ?_) (fun l q ↦ ?_)
  · rw [character_dihedralRho_x_even_mul_y, character_dihedralRho_x_even_mul_y,
      zeta_even_shift_half (by omega)]
  · simp [character_dihedralRho_x_odd_mul_y]
theorem dihedralRho_sub_equiv (k r : ℕ) (hk : 2 ≤ k) {t : ℕ} (ht : t ≤ 2 * r + 1) (s : ℕ) :
    Nonempty ((dihedralRho k r hk (2 * r + 1 - t) s).Equiv (dihedralRho k r hk t (2 ^ (k - 2) +
    s))) := by
  apply Representation.nonempty_equiv_of_character_eq
  refine character_eq_of_normalForm (by omega) (fun l q ↦ ?_) (fun l q ↦ ?_)
  · rw [character_dihedralRho_x_even_mul_y, character_dihedralRho_x_even_mul_y,
      zeta_even_shift_quarter hk]
    have hsign : (-1 : ℂ) ^ ((2 * r + 1 - t) * l) = (-1 : ℂ) ^ l * (-1 : ℂ) ^ (t * l) := by
      apply mul_right_cancel₀ (b := (-1 : ℂ) ^ (t * l)) (pow_ne_zero _ (by norm_num))
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel ht, mul_assoc, neg_one_pow_mul_self, mul_one,
        add_mul, one_mul, mul_assoc, pow_add, neg_one_pow_two_mul, one_mul]
    have hy : zeta (2 * r + 1) ^ ((2 * r + 1 - t) * q) = (zeta (2 * r + 1) ^ (t * q))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← pow_add, ← add_mul, Nat.sub_add_cancel ht, pow_mul, zeta_pow_self, one_pow])
    rw [hsign, hy, inv_inv]; ring
  · simp [character_dihedralRho_x_odd_mul_y]
/-- Bijection between `Fin (2 ^ k) ⊕ (Fin (2 * r) × Fin (2 ^ (k - 2)))` and
`TauCeti.irreducibleCharacters ℂ (DihedralPresented k r)` for $2 \le k$. -/
noncomputable def dihedralIrreducibleCharactersEquiv (k r : ℕ) (hk : 2 ≤ k) : (Fin (2 ^ k) ⊕ (Fin
    (2 * r) × Fin (2 ^ (k - 2)))) ≃ irreducibleCharacters ℂ (DihedralPresented k r) := by
  let f : Fin (2 ^ k) ⊕ (Fin (2 * r) × Fin (2 ^ (k - 2))) →
      irreducibleCharacters ℂ (DihedralPresented k r)
    | .inl j => ⟨(dihedralAlpha k r j.val).character, character_mem_irreducibleCharacters _⟩
    | .inr (t, s) =>
      have : (dihedralRho k r hk (t.val + 1) s.val).IsIrreducible :=
        isIrreducible_dihedralRho hk s.val (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      ⟨(dihedralRho k r hk (t.val + 1) s.val).character, character_mem_irreducibleCharacters _⟩
  have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    simpa [Nat.sub_sub] using two_pow_split (k := k - 1) (by omega)
  have h2k1 := two_pow_split (k := k) (by omega)
  refine Equiv.ofBijective f (bij_of_inj_card (fun u₁ u₂ heq ↦ ?_) ?_)
  · have hfun : (f u₁).1 = (f u₂).1 := congrArg Subtype.val heq
    rcases u₁ with j₁ | ⟨t₁, s₁⟩ <;> rcases u₂ with j₂ | ⟨t₂, s₂⟩
    · dsimp only [f] at hfun; have hx := congrFun hfun (dihedralX k r ^ 1 * dihedralY k r ^ 0)
      rw [character_dihedralAlpha_normalForm, character_dihedralAlpha_normalForm, one_mul,
        one_mul] at hx
      exact congrArg Sum.inl (Fin.ext
        ((isPrimitiveRoot_zeta (Nat.two_pow_pos k)).pow_inj j₁.isLt j₂.isLt hx))
    · dsimp only [f] at hfun; have h1 := congrFun hfun 1
      rw [Representation.char_one, Representation.char_one] at h1
      norm_num [Module.finrank_fin_fun] at h1
    · dsimp only [f] at hfun; have h1 := congrFun hfun 1
      rw [Representation.char_one, Representation.char_one] at h1
      norm_num [Module.finrank_fin_fun] at h1
    · dsimp only [f] at hfun
      have hs1 := s₁.isLt; have hs2 := s₂.isLt; have ht1 := t₁.isLt; have ht2 := t₂.isLt
      have hy := congrFun hfun (dihedralX k r ^ (2 * 0) * dihedralY k r ^ 1)
      rw [character_dihedralRho_x_even_mul_y, character_dihedralRho_x_even_mul_y] at hy
      simp only [mul_zero, zero_mul, pow_zero, one_mul, mul_one] at hy
      let u := zeta (2 * r + 1) ^ (t₁.val + 1); let v := zeta (2 * r + 1) ^ (t₂.val + 1)
      have hu0 : u ≠ 0 := pow_ne_zero _ (zeta_ne_zero _)
      have hv0 : v ≠ 0 := pow_ne_zero _ (zeta_ne_zero _)
      have hquad : (u - v) * (u * v - 1) = 0 := by
        rw [show (u - v) * (u * v - 1) = (u + u⁻¹ - (v + v⁻¹)) * (u * v) by
          field_simp [hu0, hv0]; ring, sub_eq_zero.mpr hy, zero_mul]
      have hx2 := congrFun hfun (dihedralX k r ^ (2 * 1))
      rw [character_dihedralRho_x_even, character_dihedralRho_x_even] at hx2
      simp only [mul_one] at hx2
      rcases mul_eq_zero.mp hquad with huv | huv1
      · have ht' : t₁.val = t₂.val := by
          have := (isPrimitiveRoot_zeta (by omega : 0 < 2 * r + 1)).pow_inj
            (by omega) (by omega) (sub_eq_zero.mp huv); omega
        rw [ht'] at hx2
        have hc0 : (-1 : ℂ) ^ (t₂.val + 1) * 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
        have hs_eq : 2 * s₁.val = 2 * s₂.val :=
          (isPrimitiveRoot_zeta (Nat.two_pow_pos k)).pow_inj
            (by omega) (by omega) (mul_left_cancel₀ hc0 hx2)
        have hs' : s₁ = s₂ := Fin.ext (by omega)
        rw [Fin.ext ht', hs']
      · rcases (isPrimitiveRoot_zeta (by omega : 0 < 2 * r + 1)).dvd_of_pow_eq_one _
          (pow_add (zeta (2 * r + 1)) (t₁.val + 1) (t₂.val + 1) ▸
            sub_eq_zero.mp huv1) with ⟨m, hm⟩
        have hsum : (t₁.val + 1) + (t₂.val + 1) = 2 * r + 1 := by
          rcases m with _ | _ | m <;> simp only [mul_zero, Nat.mul_succ] at hm <;> omega
        have hsign : (-1 : ℂ) ^ (t₂.val + 1) = -((-1 : ℂ) ^ (t₁.val + 1)) := by
          apply mul_left_cancel₀ (pow_ne_zero (t₁.val + 1) (by norm_num : (-1 : ℂ) ≠ 0))
          rw [← pow_add, hsum, mul_neg, neg_one_pow_mul_self, pow_add, neg_one_pow_two_mul,
            pow_one, one_mul]
        rw [hsign] at hx2
        have hs_neg : zeta (2 ^ k) ^ (2 * s₁.val) = zeta (2 ^ k) ^ (2 ^ (k - 1) + 2 * s₂.val) :=
          by
          rw [pow_add, zeta_pow_half (by omega)]
          apply mul_left_cancel₀ (mul_ne_zero
            (pow_ne_zero (t₁.val + 1) (by norm_num : (-1 : ℂ) ≠ 0)) (by norm_num : (2 : ℂ) ≠ 0))
          linear_combination hx2
        have : 2 * s₁.val = 2 ^ (k - 1) + 2 * s₂.val :=
          (isPrimitiveRoot_zeta (Nat.two_pow_pos k)).pow_inj (by omega) (by omega) hs_neg
        omega
  · have : NeZero (Nat.card (DihedralPresented k r) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr (by rw [card_dihedralPresented k r (by omega)]; positivity)⟩
    let _ : Invertible (Nat.card (DihedralPresented k r) : ℂ) := invertibleOfNonzero (NeZero.ne _)
    rw [card_irreducibleCharacters, card_conjClasses_dihedralPresented k r (by omega)]
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]; linarith [congrArg (r * ·) h2k2, h2k1]
@[simp] theorem dihedralIrreducibleCharactersEquiv_inl (k r : ℕ) (hk : 2 ≤ k) (j : Fin (2 ^ k)) :
    (dihedralIrreducibleCharactersEquiv k r hk (.inl j)).1 =
      (dihedralAlpha k r j.val).character := by rfl
@[simp] theorem dihedralIrreducibleCharactersEquiv_inr (k r : ℕ) (hk : 2 ≤ k)
    (ts : Fin (2 * r) × Fin (2 ^ (k - 2))) :
    (dihedralIrreducibleCharactersEquiv k r hk (.inr ts)).1 =
      (dihedralRho k r hk (ts.1.val + 1) ts.2.val).character := by rfl

end Papers.arxiv_2507_23171
