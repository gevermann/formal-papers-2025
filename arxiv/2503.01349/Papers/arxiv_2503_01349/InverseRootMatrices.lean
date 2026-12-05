module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.BernoulliMatrixFactorization

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-!
# Explicit Inverses of the Sine and Cosine Root Matrices

This module formalizes the explicit inverses $S^{-1}$ and $C^{-1}$ of the sine and cosine
root-of-unity matrices for square-free moduli $n \ge 3$ in Section 3 of Kurt Girstmair's
*"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`), using the divisor-congruence count
$\lambda(k)$ and Ramanujan-sum identities.

## Main declarations

* `Papers.«arxiv-2503.01349».divCongrCount`, `Papers.«arxiv-2503.01349».rhoParity`: the divisor
  congruence count $\lambda(k)$ and parity constant $\rho_n$.
* `Papers.«arxiv-2503.01349».invSinRoot`, `Papers.«arxiv-2503.01349».invCosRoot`: the inverse
  root combinations $\widehat{s}_k$ and $\widehat{c}_k$.
* `Papers.«arxiv-2503.01349».invSinRootMatrix`, `Papers.«arxiv-2503.01349».invCosRootMatrix`,
  `Papers.«arxiv-2503.01349».invSinRootMatrix_eq_inv`,
  `Papers.«arxiv-2503.01349».invCosRootMatrix_eq_inv`: explicit matrix inverses $S^{-1}$ and
  $C^{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Section 3 inverse root matrices $S^{-1}$ and $C^{-1}$ (`main.tex`:539–565):
    `divCongrCount`, `rhoParity`, `invSinRoot`, `invCosRoot`, `invSinRootMatrix`,
    `invCosRootMatrix`, `sinRootMatrix_mul_invSinRootMatrix`, `invSinRootMatrix_eq_inv`,
    `cosRootMatrix_mul_invCosRootMatrix`, `invCosRootMatrix_eq_inv`.
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-- Divisor congruence count $\lambda(k) = |\{q \ge 3 : q \mid n,\, k \equiv 1 \pmod q\}|$. -/
def divCongrCount (n : ℕ) (k : ℤ) : ℕ :=
  (n.divisors.filter fun q : ℕ ↦ 3 ≤ q ∧ k ≡ 1 [ZMOD (q : ℤ)]).card

/-- Definitional unfolding of `divCongrCount`. -/
theorem divCongrCount_def (n : ℕ) (k : ℤ) :
    divCongrCount n k = (n.divisors.filter fun q : ℕ ↦ 3 ≤ q ∧ k ≡ 1 [ZMOD (q : ℤ)]).card := rfl

/-- Parity constant $\rho_n = 2$ if $n$ is odd and $4$ if $n$ is even. -/
def rhoParity (n : ℕ) : ℚ :=
  if Odd n then 2 else 4

/-- Definitional unfolding of `rhoParity`. -/
theorem rhoParity_def (n : ℕ) :
    rhoParity n = if Odd n then 2 else 4 := rfl

/-- Inverse sine-root linear combination
$\widehat{s}_k = -\frac{1}{n} \sum_{l \in \mathcal{R}} (\lambda(kl) - \lambda(-kl)) s_l$. -/
noncomputable def invSinRoot (n : ℕ) (k : ℤ) : ℂ :=
  (-1 / (n : ℂ)) *
    ∑ l ∈ halfResidues n,
      (((divCongrCount n (k * (l : ℤ)) : ℚ) -
        (divCongrCount n (-k * (l : ℤ)) : ℚ)) : ℂ) * sinRoot n (l : ℤ)

/-- Definitional unfolding of `invSinRoot`. -/
theorem invSinRoot_def (n : ℕ) (k : ℤ) :
    invSinRoot n k =
      (-1 / (n : ℂ)) *
        ∑ l ∈ halfResidues n,
          (((divCongrCount n (k * (l : ℤ)) : ℚ) -
            (divCongrCount n (-k * (l : ℤ)) : ℚ)) : ℂ) * sinRoot n (l : ℤ) := rfl

/-- Inverse cosine-root linear combination
$\widehat{c}_k = \frac{1}{n} \sum_{l \in \mathcal{R}} (\lambda(kl) + \lambda(-kl) + \rho_n) c_l$. -/
noncomputable def invCosRoot (n : ℕ) (k : ℤ) : ℂ :=
  (1 / (n : ℂ)) *
    ∑ l ∈ halfResidues n,
      (((divCongrCount n (k * (l : ℤ)) : ℚ) +
        (divCongrCount n (-k * (l : ℤ)) : ℚ) + rhoParity n) : ℂ) * cosRoot n (l : ℤ)

/-- Definitional unfolding of `invCosRoot`. -/
theorem invCosRoot_def (n : ℕ) (k : ℤ) :
    invCosRoot n k =
      (1 / (n : ℂ)) *
        ∑ l ∈ halfResidues n,
          (((divCongrCount n (k * (l : ℤ)) : ℚ) +
            (divCongrCount n (-k * (l : ℤ)) : ℚ) + rhoParity n) : ℂ) * cosRoot n (l : ℤ) := rfl

/-- Explicit inverse sine-root matrix $(\widehat{s}_{j k^*})_{j, k \in \mathcal{R}}$. -/
noncomputable def invSinRootMatrix (n : ℕ) : Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ invSinRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `invSinRootMatrix`. -/
theorem invSinRootMatrix_def (n : ℕ) :
    invSinRootMatrix n =
      Matrix.of fun j k ↦ invSinRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

/-- Explicit inverse cosine-root matrix $(\widehat{c}_{j k^*})_{j, k \in \mathcal{R}}$. -/
noncomputable def invCosRootMatrix (n : ℕ) : Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ invCosRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `invCosRootMatrix`. -/
theorem invCosRootMatrix_def (n : ℕ) :
    invCosRootMatrix n =
      Matrix.of fun j k ↦ invCosRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

private def zmodDivCongrCount (n : ℕ) (x : ZMod n) : ℕ :=
  (n.divisors.filter fun q : ℕ ↦ 3 ≤ q ∧ (x.val : ℤ) ≡ 1 [ZMOD (q : ℤ)]).card

private lemma divCongrCount_eq_zmodDivCongrCount {n : ℕ} [NeZero n] (k : ℤ) :
    divCongrCount n k = zmodDivCongrCount n (k : ZMod n) := by
  dsimp only [divCongrCount, zmodDivCongrCount]
  congr 1
  ext q
  simp only [Finset.mem_filter]
  refine and_congr_right fun hq ↦ and_congr_right fun _ ↦ ?_
  have hmod : (((k : ZMod n).val : ℤ)) ≡ k [ZMOD (q : ℤ)] := by
    have hn_mod : (((k : ZMod n).val : ℤ)) ≡ k [ZMOD (n : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact hn_mod.of_dvd (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_divisors hq))
  exact ⟨fun h ↦ hmod.trans h, fun h ↦ hmod.symm.trans h⟩

private lemma invSinRoot_eq_sum_units {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℤ) :
    invSinRoot n k =
      (-1 / (n : ℂ)) *
        ∑ u : (ZMod n)ˣ,
          (((zmodDivCongrCount n ((k : ZMod n) * (u : ZMod n)) : ℚ) -
            (zmodDivCongrCount n (-(k : ZMod n) * (u : ZMod n)) : ℚ)) : ℂ) *
            (zetaCyc n) ^ ((u : ZMod n).val : ℤ) := by
  have hn0 : 0 < n := by omega
  rw [invSinRoot_def]
  congr 1
  rw [sum_units_eq_sum_halfResidues hn, ← Finset.sum_coe_sort (halfResidues n)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpos : (((k : ZMod n) * ((halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n))) =
      ((k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hneg : (-(k : ZMod n) * ((halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n)) =
      ((-k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hpos' : (((k : ZMod n) * ((-halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n))) =
      ((-k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hneg' : (-(k : ZMod n) * ((-halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n)) =
      ((k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hz1 : (zetaCyc n) ^ (((halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n).val : ℤ) =
      (zetaCyc n) ^ (l.1 : ℤ) := by
    rw [val_halfResiduesUnit, ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hn l.2).2]
  have hz2 : (zetaCyc n) ^ (((-halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n).val : ℤ) =
      (zetaCyc n) ^ (-(l.1 : ℤ)) := by
    refine zetaCyc_zpow_congr hn0 ?_
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_neg,
      val_halfResiduesUnit, Int.cast_neg, Int.cast_natCast]
  rw [divCongrCount_eq_zmodDivCongrCount, divCongrCount_eq_zmodDivCongrCount,
    hpos, hneg, hpos', hneg', hz1, hz2, sinRoot_def]
  push_cast; ring

private lemma invCosRoot_eq_sum_units {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℤ) :
    invCosRoot n k =
      (1 / (n : ℂ)) *
        ∑ u : (ZMod n)ˣ,
          (((zmodDivCongrCount n ((k : ZMod n) * (u : ZMod n)) : ℚ) +
            (zmodDivCongrCount n (-(k : ZMod n) * (u : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
            (zetaCyc n) ^ ((u : ZMod n).val : ℤ) := by
  have hn0 : 0 < n := by omega
  rw [invCosRoot_def]
  congr 1
  rw [sum_units_eq_sum_halfResidues hn, ← Finset.sum_coe_sort (halfResidues n)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpos : (((k : ZMod n) * ((halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n))) =
      ((k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hneg : (-(k : ZMod n) * ((halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n)) =
      ((-k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hpos' : (((k : ZMod n) * ((-halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n))) =
      ((-k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hneg' : (-(k : ZMod n) * ((-halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n)) =
      ((k * (l.1 : ℤ) : ℤ) : ZMod n) := by simp [val_halfResiduesUnit]
  have hz1 : (zetaCyc n) ^ (((halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n).val : ℤ) =
      (zetaCyc n) ^ (l.1 : ℤ) := by
    rw [val_halfResiduesUnit, ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hn l.2).2]
  have hz2 : (zetaCyc n) ^ (((-halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n).val : ℤ) =
      (zetaCyc n) ^ (-(l.1 : ℤ)) := by
    refine zetaCyc_zpow_congr hn0 ?_
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_neg,
      val_halfResiduesUnit, Int.cast_neg, Int.cast_natCast]
  rw [divCongrCount_eq_zmodDivCongrCount, divCongrCount_eq_zmodDivCongrCount,
    hpos, hneg, hpos', hneg', hz1, hz2, cosRoot_def]
  push_cast; ring

/-- Identification of `(zetaCyc n) ^ (x.val : ℤ)` with `ZMod.stdAddChar x`. -/
theorem zetaCyc_zpow_val_eq_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    (zetaCyc n) ^ (x.val : ℤ) = ZMod.stdAddChar x := by
  have hn0 : 0 < n := NeZero.pos n
  rw [zetaCyc_zpow_eq_exp hn0]
  conv_rhs =>
    rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast, ZMod.stdAddChar_coe]

private lemma sum_units_congr_one_ramanujanSum {n q : ℕ} [NeZero n] [NeZero q]
    (hsq : Squarefree n) (hq : q ∣ n) (b : (ZMod n)ˣ) :
    (∑ v ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
        (fun (v : (ZMod n)ˣ) ↦ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q : ℤ)]),
      ZMod.ramanujanSum n ((v : ZMod n) + (b : ZMod n))) =
    ZMod.ramanujanSum q (1 + ((b : ZMod n).val : ZMod q)) := by
  have hn0 : 0 < n := NeZero.pos n
  have hq0 : 0 < q := NeZero.pos q
  set d : ℕ := n / q
  have hdq_eq : d * q = n := Nat.div_mul_cancel hq
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hn0 hq) hq0
  have hcop_dq : d.Coprime q := by
    rw [Nat.coprime_comm]
    exact squarefree_coprime_div hsq hq
  have : NeZero d := ⟨hd0.ne'⟩
  let crt := ZMod.chineseRemainder hcop_dq
  let equivN : ZMod n ≃+* ZMod d × ZMod q := (ZMod.ringEquivCongr hdq_eq.symm).trans crt
  have h_eq (z : ZMod n) : equivN z = ((z.val : ZMod d), (z.val : ZMod q)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    rfl
  let liftD : (ZMod d)ˣ → (ZMod n)ˣ := fun u ↦
    (Units.mapEquiv equivN.symm.toMulEquiv)
      ⟨((u : ZMod d), 1), ((u⁻¹ : ZMod d), 1), by ext <;> simp, by ext <;> simp⟩
  have hliftD_inj : Function.Injective liftD := fun u₁ u₂ h ↦
    Units.ext (Prod.mk.inj
      (congrArg Units.val ((Units.mapEquiv equivN.symm.toMulEquiv).injective h))).1
  have hbij :
      (∑ v ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
          (fun (v : (ZMod n)ˣ) ↦ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q : ℤ)]),
        ZMod.ramanujanSum n ((v : ZMod n) + (b : ZMod n))) =
      ∑ u : (ZMod d)ˣ, ZMod.ramanujanSum n ((liftD u : ZMod n) + (b : ZMod n)) := by
    symm
    refine Finset.sum_bij (fun u _ ↦ liftD u)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_one]
        have h1 : equivN (liftD u : ZMod n) = ((u : ZMod d), (1 : ZMod q)) :=
          RingEquiv.apply_symm_apply _ _
        exact (congrArg Prod.snd (h_eq (liftD u : ZMod n)).symm).trans (congrArg Prod.snd h1)⟩)
      (fun _ _ _ _ h ↦ hliftD_inj h)
      (fun v hv ↦ ?_)
      (fun _ _ ↦ rfl)
    have hmod_q : ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q : ℤ)] := (Finset.mem_filter.mp hv).2
    have hq_eq : (equivN (v : ZMod n)).2 = 1 := by
      rw [h_eq]
      change ((v : ZMod n).val : ZMod q) = 1
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact Int.natCast_modEq_iff.mp hmod_q
    have hunit_d : IsUnit (equivN (v : ZMod n)).1 :=
      (Prod.isUnit_iff.mp (v.isUnit.map equivN.toMonoidHom)).1
    refine ⟨hunit_d.unit, Finset.mem_univ _, ?_⟩
    apply Units.ext; apply equivN.injective
    have h1 : (liftD hunit_d.unit : ZMod n) =
        equivN.symm ((hunit_d.unit : ZMod d), (1 : ZMod q)) := rfl
    rw [h1, RingEquiv.apply_symm_apply]; ext <;> simp [hq_eq]
  rw [hbij]
  conv_lhs => simp only [ZMod.ramanujanSum_eq_sum_units]
  rw [Finset.sum_comm]
  let c₀ : ZMod n := equivN.symm (0, 1)
  have hqd_unit : IsUnit (q : ZMod d) := (ZMod.isUnit_iff_coprime q d).mpr hcop_dq.symm
  have hqd_inv_unit : IsUnit (q : ZMod d)⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨(q : ZMod d), ZMod.inv_mul_of_unit _ hqd_unit⟩
  have hsum_w : ∀ w : (ZMod n)ˣ,
      (∑ u : (ZMod d)ˣ, ZMod.stdAddChar (((liftD u : ZMod n) + (b : ZMod n)) * (w : ZMod n))) =
      (μ d : ℂ) * ZMod.stdAddChar ((c₀ + (b : ZMod n)) * (w : ZMod n)) := by
    intro w
    have hwd_unit : IsUnit ((equivN (w : ZMod n)).1 * (q : ZMod d)⁻¹) :=
      (Prod.isUnit_iff.mp (w.isUnit.map equivN.toMonoidHom)).1.mul hqd_inv_unit
    have hdiff_d (u : (ZMod d)ˣ) : (liftD u : ZMod n) - c₀ =
        equivN.symm ((u : ZMod d), 0) := by
      apply equivN.injective
      have h1 : (liftD u : ZMod n) = equivN.symm ((u : ZMod d), (1 : ZMod q)) := rfl
      rw [map_sub, h1, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      ext <;> simp
    have hchar_split (u : (ZMod d)ˣ) :
        ZMod.stdAddChar (((liftD u : ZMod n) + (b : ZMod n)) * (w : ZMod n)) =
        ZMod.stdAddChar ((c₀ + (b : ZMod n)) * (w : ZMod n)) *
          ZMod.stdAddChar (((equivN (w : ZMod n)).1 * (q : ZMod d)⁻¹) * (u : ZMod d)) := by
      have hadd : ((liftD u : ZMod n) + (b : ZMod n)) * (w : ZMod n) =
          (c₀ + (b : ZMod n)) * (w : ZMod n) + ((liftD u : ZMod n) - c₀) * (w : ZMod n) := by
        ring
      rw [hadd, AddChar.map_add_eq_mul]
      congr 1
      let x : ZMod d := (equivN (w : ZMod n)).1 * (q : ZMod d)⁻¹ * (u : ZMod d)
      have hx_cast : ((liftD u : ZMod n) - c₀) * (w : ZMod n) =
          (q : ZMod n) * (x.val : ZMod n) := by
        apply equivN.injective
        rw [map_mul, hdiff_d u, RingEquiv.apply_symm_apply, map_mul, map_natCast, map_natCast]
        ext
        · change (u : ZMod d) * (equivN (w : ZMod n)).1 = (q : ZMod d) * (x.val : ZMod d)
          rw [ZMod.natCast_zmod_val]
          dsimp only [x]
          rw [← mul_assoc, mul_left_comm (q : ZMod d), ZMod.mul_inv_of_unit _ hqd_unit,
            mul_one, mul_comm]
        · change (0 : ZMod q) * (equivN (w : ZMod n)).2 = (q : ZMod q) * (x.val : ZMod q)
          rw [ZMod.natCast_self, zero_mul, zero_mul]
      rw [hx_cast, ← zetaCyc_zpow_val_eq_stdAddChar, ← zetaCyc_zpow_val_eq_stdAddChar]
      have hval_lt : q * x.val < n := by
        rw [← hdq_eq, mul_comm d q]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hq0
      have hval_eq : ((q : ZMod n) * (x.val : ZMod n)).val = q * x.val := by
        rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hval_lt]
      rw [hval_eq, zetaCyc_zpow_eq_exp hn0, zetaCyc_zpow_eq_exp hd0]
      congr 1
      have hdqC : (d : ℂ) * (q : ℂ) = (n : ℂ) := by exact_mod_cast hdq_eq
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
      rw [← hdqC]; dsimp only [x]; push_cast; field_simp [hdC, hqC]
    simp_rw [hchar_split]
    rw [← Finset.mul_sum, ← ZMod.ramanujanSum_eq_sum_units,
      ZMod.ramanujanSum_of_isUnit hwd_unit, mul_comm]
  simp_rw [hsum_w]
  rw [← Finset.mul_sum, ← ZMod.ramanujanSum_eq_sum_units,
    ZMod.ramanujanSum_eq_holder, ZMod.ramanujanSum_eq_holder]
  have hgcd_eq : Nat.gcd (c₀ + (b : ZMod n)).val n =
      Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q := by
    have h_dvd_d : Nat.Coprime (c₀ + (b : ZMod n)).val d := by
      rw [← ZMod.isUnit_iff_coprime]
      have h1 : ((c₀ + (b : ZMod n)).val : ZMod d) = (equivN (c₀ + (b : ZMod n))).1 :=
        (congrArg Prod.fst (h_eq _)).symm
      rw [h1, map_add, Prod.fst_add, show (equivN c₀).1 = 0 from by
        dsimp [c₀]; rw [RingEquiv.apply_symm_apply]]
      rw [zero_add]
      exact (Prod.isUnit_iff.mp (b.isUnit.map equivN.toMonoidHom)).1
    have h_mod_q : ((c₀ + (b : ZMod n)).val : ZMod q) = 1 + ((b : ZMod n).val : ZMod q) := by
      have h1 : ((c₀ + (b : ZMod n)).val : ZMod q) = (equivN (c₀ + (b : ZMod n))).2 :=
        (congrArg Prod.snd (h_eq _)).symm
      rw [h1, map_add, Prod.snd_add, show (equivN c₀).2 = 1 from by
        dsimp [c₀]; rw [RingEquiv.apply_symm_apply]]
      rw [h_eq (b : ZMod n)]
    have hgcd_q : Nat.gcd (c₀ + (b : ZMod n)).val q =
        Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q := by
      calc Nat.gcd (c₀ + (b : ZMod n)).val q
          = Nat.gcd q (c₀ + (b : ZMod n)).val := Nat.gcd_comm _ _
        _ = Nat.gcd ((c₀ + (b : ZMod n)).val % q) q := Nat.gcd_rec q _
        _ = Nat.gcd ((c₀ + (b : ZMod n)).val : ZMod q).val q := by rw [ZMod.val_natCast]
        _ = Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q := by rw [h_mod_q]
    have hgcd_d_mul : Nat.gcd (c₀ + (b : ZMod n)).val (d * q) =
        Nat.gcd (c₀ + (b : ZMod n)).val q := by
      refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left q d)))
      refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      exact (h_dvd_d.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left
        (Nat.gcd_dvd_right _ _)
    conv_lhs => arg 2; rw [← hdq_eq]
    rw [hgcd_d_mul, hgcd_q]
  have hdiv_eq : n / Nat.gcd (c₀ + (b : ZMod n)).val n =
      d * (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q) := by
    rw [hgcd_eq]
    conv_lhs => arg 1; rw [← hdq_eq]
    exact Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ q)
  have hcop_div : d.Coprime (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q) :=
    hcop_dq.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ q))
  have hmu_split : μ (n / Nat.gcd (c₀ + (b : ZMod n)).val n) =
      μ d * μ (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q) := by
    rw [hdiv_eq]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_div
  have hphi_split : n.totient / (n / Nat.gcd (c₀ + (b : ZMod n)).val n).totient =
      q.totient / (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q).totient := by
    rw [hdiv_eq]
    conv_lhs => arg 1; arg 1; rw [← hdq_eq]
    rw [Nat.totient_mul hcop_dq, Nat.totient_mul hcop_div,
      Nat.mul_div_mul_left _ _ (Nat.totient_pos.mpr hd0)]
  have hd_dvd : d ∣ n := ⟨q, hdq_eq.symm⟩
  have hmu_sq : (μ d : ℂ) * (μ d : ℂ) = 1 := by
    rw [← sq]
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq.squarefree_of_dvd hd_dvd)
  rw [hmu_split, hphi_split]
  push_cast
  calc (μ d : ℂ) * ((μ d : ℂ) * (μ (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q) : ℂ) *
        ((q.totient / (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q).totient : ℕ) : ℂ))
      = ((μ d : ℂ) * (μ d : ℂ)) * (μ (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q) : ℂ) *
          ((q.totient / (q / Nat.gcd (1 + ((b : ZMod n).val : ZMod q)).val q).totient : ℕ) :
            ℂ) := by
        ring
    _ = _ := by rw [hmu_sq, one_mul]

private lemma sum_filter_divisors_ramanujanSum {n : ℕ} [NeZero n]
    (b : (ZMod n)ˣ) :
    (∑ q : n.divisors,
      if 3 ≤ q.1 then ZMod.ramanujanSum q.1 (1 + ((b : ZMod n).val : ZMod q.1)) else 0) =
    (if (1 + (b : ZMod n)) = 0 then (n : ℂ) else 0) -
      (if Odd n then (1 : ℂ) else 2) := by
  have hn0 : 0 < n := NeZero.pos n
  have hfull := ZMod.sum_divisors_ramanujanSum n (1 + ((b : ZMod n).val : ℤ))
  have hdvd_iff : ((n : ℤ) ∣ 1 + ((b : ZMod n).val : ℤ)) ↔ (1 + (b : ZMod n)) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hcongr : (∑ q : n.divisors, ZMod.ramanujanSum q.1 ((1 + ((b : ZMod n).val : ℤ) : ℤ) :
        ZMod q.1)) =
      ∑ q : n.divisors, ZMod.ramanujanSum q.1 (1 + ((b : ZMod n).val : ZMod q.1)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1; push_cast; rfl
  rw [hcongr, if_congr hdvd_iff rfl rfl] at hfull
  let d1 : n.divisors := ⟨1, Nat.one_mem_divisors.mpr hn0.ne'⟩
  have hram1 : ZMod.ramanujanSum d1.1 (1 + ((b : ZMod n).val : ZMod d1.1)) = 1 :=
    ZMod.ramanujanSum_modOne _
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd]
    have hsplit : (∑ q : n.divisors,
        if 3 ≤ q.1 then ZMod.ramanujanSum q.1 (1 + ((b : ZMod n).val : ZMod q.1)) else 0) =
        ∑ q ∈ Finset.univ.erase d1,
          ZMod.ramanujanSum q.1 (1 + ((b : ZMod n).val : ZMod q.1)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      have hqd : q.1 ∣ n := Nat.dvd_of_mem_divisors q.2
      have hq0 : q.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hqd hn0).ne'
      have hq2 : q.1 ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ hqd)
      constructor
      · intro hq3 hd1
        have : q.1 = 1 := congrArg Subtype.val hd1
        omega
      · intro hne
        have hq1 : q.1 ≠ 1 := fun h1 ↦ hne (Subtype.ext h1)
        omega
    rw [hsplit]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d1), hram1] at hfull
    linear_combination hfull
  · rw [ite_eq_right hodd]
    have h2_dvd : 2 ∣ n := (Nat.not_odd_iff_even.mp hodd).two_dvd
    let d2 : n.divisors := ⟨2, Nat.mem_divisors.mpr ⟨h2_dvd, hn0.ne'⟩⟩
    have hd2_ne : d2 ≠ d1 := fun h ↦ by
      have : (2 : ℕ) = 1 := congrArg Subtype.val h
      omega
    have hram2 : ZMod.ramanujanSum d2.1 (1 + ((b : ZMod n).val : ZMod d2.1)) = 1 := by
      have hb_cop2 : Nat.Coprime (b : ZMod n).val 2 :=
        (ZMod.val_coe_unit_coprime b).coprime_dvd_right h2_dvd
      have hb_odd : Odd (b : ZMod n).val := Nat.coprime_two_right.mp hb_cop2
      have hzero2 : (1 + ((b : ZMod n).val : ZMod d2.1)) = 0 := by
        change (1 + ((b : ZMod n).val : ZMod 2)) = 0
        rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact Even.two_dvd (Odd.add_odd odd_one hb_odd)
      rw [hzero2, ZMod.ramanujanSum_zero]
      norm_num [d2]
    have hsplit : (∑ q : n.divisors,
        if 3 ≤ q.1 then ZMod.ramanujanSum q.1 (1 + ((b : ZMod n).val : ZMod q.1)) else 0) =
        ∑ q ∈ (Finset.univ.erase d1).erase d2,
          ZMod.ramanujanSum q.1 (1 + ((b : ZMod n).val : ZMod q.1)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      have hqd : q.1 ∣ n := Nat.dvd_of_mem_divisors q.2
      have hq0 : q.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hqd hn0).ne'
      constructor
      · intro hq3
        refine ⟨fun h2 ↦ ?_, fun h1 ↦ ?_⟩
        · have : q.1 = 2 := congrArg Subtype.val h2; omega
        · have : q.1 = 1 := congrArg Subtype.val h1; omega
      · intro ⟨hq2, hq1⟩
        have hq1' : q.1 ≠ 1 := fun h1 ↦ hq1 (Subtype.ext h1)
        have hq2' : q.1 ≠ 2 := fun h2 ↦ hq2 (Subtype.ext h2)
        omega
    rw [hsplit]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d1),
      ← Finset.add_sum_erase (Finset.univ.erase d1) _
        (Finset.mem_erase.mpr ⟨hd2_ne, Finset.mem_univ d2⟩),
      hram1, hram2] at hfull
    linear_combination hfull

private lemma sinRootMatrix_mul_invSinRootMatrix_entry {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (j k : halfResidues n) :
    (sinRootMatrix n * invSinRootMatrix n) j k = if j = k then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  let uj : (ZMod n)ˣ := halfResiduesUnit n j
  let uk : (ZMod n)ˣ := halfResiduesUnit n k
  let a : (ZMod n)ˣ := uj * uk⁻¹
  rw [Matrix.mul_apply]
  have hterm_eq (m : halfResidues n) :
      sinRootMatrix n j m * invSinRootMatrix n m k =
        (-1 / (n : ℂ)) *
          ((zetaCyc n) ^ (((a * (halfResiduesUnit n m * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) -
           (zetaCyc n) ^
             (((-(a * (halfResiduesUnit n m * uk⁻¹)⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          ∑ v : (ZMod n)ˣ,
            (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
              (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
              (zetaCyc n) ^
                ((((halfResiduesUnit n m * uk⁻¹)⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
    simp only [sinRootMatrix_def, invSinRootMatrix_def, Matrix.of_apply]
    have hcast_s : ((modRep n ((j.1 : ℤ) * (invMod n m.1 : ℤ)) : ℕ) : ZMod n) =
        ((a * (halfResiduesUnit n m * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
      rw [natCast_modRep_zmod]
      simp [a, uj, uk, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
    have hs1 : (zetaCyc n) ^ (modRep n ((j.1 : ℤ) * (invMod n m.1 : ℤ)) : ℤ) =
        (zetaCyc n) ^ (((a * (halfResiduesUnit n m * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine zetaCyc_zpow_congr hn0 ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, hcast_s]
    have hs2 : (zetaCyc n) ^ (-(modRep n ((j.1 : ℤ) * (invMod n m.1 : ℤ)) : ℤ)) =
        (zetaCyc n) ^
          (((-(a * (halfResiduesUnit n m * uk⁻¹)⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine zetaCyc_zpow_congr hn0 ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, hcast_s, Units.val_neg]
    rw [sinRoot_def, hs1, hs2, invSinRoot_eq_sum_units hn]
    let um : (ZMod n)ˣ := halfResiduesUnit n m * uk⁻¹
    have hmk_cast : ((modRep n ((m.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ) : ZMod n) =
        (um : ZMod n) := by
      rw [Int.cast_natCast, natCast_modRep_zmod]
      simp [um, uk, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
    rw [hmk_cast]
    have hsum_v :
        (∑ u : (ZMod n)ˣ,
          (((zmodDivCongrCount n ((um : ZMod n) * (u : ZMod n)) : ℚ) -
            (zmodDivCongrCount n (-(um : ZMod n) * (u : ZMod n)) : ℚ)) : ℂ) *
            (zetaCyc n) ^ ((u : ZMod n).val : ℤ)) =
        ∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
            (zetaCyc n) ^ (((um⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine Finset.sum_bij (fun u _ ↦ um * u) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun v _ ↦ ⟨um⁻¹ * v, Finset.mem_univ _, mul_inv_cancel_left um v⟩)
        (fun u _ ↦ ?_)
      simp [inv_mul_cancel_left, neg_mul]
    rw [hsum_v]
    dsimp only [um]
    ring
  let g : (ZMod n)ˣ → ℂ := fun u ↦
    ((zetaCyc n) ^ (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) -
     (zetaCyc n) ^ (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
    ∑ v : (ZMod n)ˣ,
      (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
        (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
        (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ)
  have hg_even : ∀ u : (ZMod n)ˣ, g (-u) = g u := by
    intro u
    dsimp only [g]
    have h1 : a * (-u)⁻¹ = -(a * u⁻¹) := by rw [inv_neg, mul_neg]
    have h2 : -(a * (-u)⁻¹) = a * u⁻¹ := by rw [h1, neg_neg]
    have hsum_neg :
        (∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
            (zetaCyc n) ^ ((((-u)⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
        -(∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
            (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun v _ ↦ -v) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
        (fun v _ ↦ ?_)
      have huv : (-u)⁻¹ * v = u⁻¹ * (-v) := by rw [inv_neg, neg_mul, mul_neg]
      simp only [Units.val_neg, neg_neg, huv]
      ring
    rw [h2, h1, hsum_neg]
    ring
  have hfold : 2 * ∑ m : halfResidues n, sinRootMatrix n j m * invSinRootMatrix n m k =
      (-1 / (n : ℂ)) * ∑ u : (ZMod n)ˣ, g u := by
    simp_rw [hterm_eq, mul_assoc, ← Finset.mul_sum]
    have hshift_u : ∑ u : (ZMod n)ˣ, g u = ∑ u : (ZMod n)ˣ, g (u * uk⁻¹) :=
      (Fintype.sum_equiv (Equiv.mulRight uk⁻¹) _ _ fun _ ↦ rfl).symm
    rw [hshift_u, sum_units_eq_two_mul_sum_halfResidues hn (fun u ↦ g (u * uk⁻¹))
      (fun u ↦ by rw [neg_mul]; exact hg_even (u * uk⁻¹)), nsmul_eq_mul, Nat.cast_ofNat]
    dsimp only [g]
    ring
  have hsum_u : ∑ u : (ZMod n)ˣ, g u =
      2 * ∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
        (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
         ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) := by
    dsimp only [g]
    conv_lhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ v : (ZMod n)ˣ, ∑ u : (ZMod n)ˣ,
          ((zetaCyc n) ^ (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) -
           (zetaCyc n) ^ (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          ((((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
            (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ))) =
        ∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hsub_u :
          (∑ u : (ZMod n)ˣ,
            ((zetaCyc n) ^ (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) -
             (zetaCyc n) ^ (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            ((((zmodDivCongrCount n (v : ZMod n) : ℚ) -
              (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
              (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ))) =
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
          ((∑ u : (ZMod n)ˣ, ZMod.stdAddChar (((v : ZMod n) + (a : ZMod n)) * (u : ZMod n))) -
           (∑ u : (ZMod n)ˣ, ZMod.stdAddChar (((v : ZMod n) - (a : ZMod n)) * (u : ZMod n)))) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_bij (fun u _ ↦ u⁻¹) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ inv_inj.mp h) (fun u _ ↦ ⟨u⁻¹, Finset.mem_univ _, inv_inv u⟩)
          (fun u _ ↦ ?_)
        simp only [zetaCyc_zpow_val_eq_stdAddChar]
        let c : ℂ := ((zmodDivCongrCount n (v : ZMod n) : ℚ) -
          (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) : ℂ)
        change (ZMod.stdAddChar ((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) -
            ZMod.stdAddChar ((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n)) *
            (c * ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
          c * ZMod.stdAddChar (((v : ZMod n) + (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) -
          c * ZMod.stdAddChar (((v : ZMod n) - (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n))
        have hdist :
            (ZMod.stdAddChar ((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) -
              ZMod.stdAddChar ((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n)) *
              (c * ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
            c * (ZMod.stdAddChar ((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) *
              ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) -
            c * (ZMod.stdAddChar ((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n) *
              ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) := by ring
        rw [hdist, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        have hadd1 : (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) + ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
            ((v : ZMod n) + (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          simp only [Units.val_mul]; ring
        have hadd2 : (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n) + ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
            ((v : ZMod n) - (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          simp only [Units.val_neg, Units.val_mul]; ring
        rw [hadd1, hadd2]
      rw [hsub_u, ← ZMod.ramanujanSum_eq_sum_units, ← ZMod.ramanujanSum_eq_sum_units]
    rw [hswap]
    have hsplit_v :
        (∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) -
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ)) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
        (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) -
        (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (-(v : ZMod n)) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast; ring
    have hneg_v :
        (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (-(v : ZMod n)) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
        -(∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun v _ ↦ -v) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
        (fun v _ ↦ ?_)
      simp only [Units.val_neg]
      have hc1 : ZMod.ramanujanSum n (-(v : ZMod n) + (a : ZMod n)) =
          ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)) := by
        rw [← ZMod.ramanujanSum_neg]; congr 1; ring
      have hc2 : ZMod.ramanujanSum n (-(v : ZMod n) - (a : ZMod n)) =
          ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) := by
        rw [← ZMod.ramanujanSum_neg]; congr 1; ring
      rw [hc1, hc2]; ring
    rw [hsplit_v, hneg_v, sub_neg_eq_add, ← two_mul]
  have hsum_q :
      (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
        (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
         ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
      ∑ q : n.divisors,
        if 3 ≤ q.1 then
          ZMod.ramanujanSum q.1 (1 + ((a : ZMod n).val : ZMod q.1)) -
            ZMod.ramanujanSum q.1 (1 + (((-a : (ZMod n)ˣ) : ZMod n).val : ZMod q.1))
        else 0 := by
    have hexp_cnt (v : (ZMod n)ˣ) :
        (zmodDivCongrCount n (v : ZMod n) : ℂ) =
          ∑ q : n.divisors,
            if 3 ≤ q.1 ∧ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)] then (1 : ℂ) else 0 := by
      rw [zmodDivCongrCount, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort n.divisors]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hexp_cnt, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq3 : 3 ≤ q.1
    · rw [ite_eq_left hq3]
      have hqd : q.1 ∣ n := Nat.dvd_of_mem_divisors q.2
      have hsplit_q :
          (∑ v : (ZMod n)ˣ,
            (if 3 ≤ q.1 ∧ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)] then (1 : ℂ) else 0) *
              (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) -
               ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
          (∑ v ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
              (fun (v : (ZMod n)ˣ) ↦ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)]),
            ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n))) -
          (∑ v ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
              (fun (v : (ZMod n)ˣ) ↦ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)]),
            ZMod.ramanujanSum n ((v : ZMod n) + ((-a : (ZMod n)ˣ) : ZMod n))) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Units.val_neg, ← sub_eq_add_neg, hq3, true_and]
        split_ifs <;> ring
      rw [hsplit_q, sum_units_congr_one_ramanujanSum hsq hqd a,
        sum_units_congr_one_ramanujanSum hsq hqd (-a)]
    · rw [ite_eq_right hq3]
      simp [hq3]
  have hsum_q_split :
      (∑ q : n.divisors,
        if 3 ≤ q.1 then
          ZMod.ramanujanSum q.1 (1 + ((a : ZMod n).val : ZMod q.1)) -
            ZMod.ramanujanSum q.1 (1 + (((-a : (ZMod n)ˣ) : ZMod n).val : ZMod q.1))
        else 0) =
      (∑ q : n.divisors,
        if 3 ≤ q.1 then ZMod.ramanujanSum q.1 (1 + ((a : ZMod n).val : ZMod q.1)) else 0) -
      (∑ q : n.divisors,
        if 3 ≤ q.1 then
          ZMod.ramanujanSum q.1 (1 + (((-a : (ZMod n)ˣ) : ZMod n).val : ZMod q.1))
        else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_q, hsum_q_split, sum_filter_divisors_ramanujanSum a,
    sum_filter_divisors_ramanujanSum (-a)] at hsum_u
  have ha_ne_neg1 : (1 + (a : ZMod n)) ≠ 0 := by
    intro h0
    have ha_neg : (a : ZMod n) = -1 := eq_neg_of_add_eq_zero_right h0
    have hjk_neg : (j.1 : ZMod n) + (k.1 : ZMod n) = 0 := by
      have h1 : ((uj * uk⁻¹ : (ZMod n)ˣ) : ZMod n) * (uk : ZMod n) =
          (-1 : ZMod n) * (uk : ZMod n) := by
        rw [← ha_neg]
      rw [← Units.val_mul, inv_mul_cancel_right, neg_one_mul] at h1
      simp only [uj, uk, val_halfResiduesUnit] at h1
      rw [h1, neg_add_cancel]
    have hdvd : n ∣ j.1 + k.1 := (ZMod.natCast_eq_zero_iff _ n).mp (by simpa using hjk_neg)
    have := two_mul_lt_of_mem_halfResidues hn j.2
    have := two_mul_lt_of_mem_halfResidues hn k.2
    have := (pos_and_lt_of_mem_halfResidues hn j.2).1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have ha_eq_1 : (1 + ((-a : (ZMod n)ˣ) : ZMod n) = 0) ↔ j = k := by
    rw [Units.val_neg, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro h1
      have hjk_eq : (j.1 : ZMod n) = (k.1 : ZMod n) := by
        have h := congrArg (· * (uk : ZMod n)) h1.symm
        dsimp only [a] at h
        rw [one_mul, ← Units.val_mul, inv_mul_cancel_right] at h
        simpa [uj, uk, val_halfResiduesUnit] using h
      rw [ZMod.natCast_eq_natCast_iff] at hjk_eq
      exact Subtype.ext (Nat.ModEq.eq_of_lt_of_lt hjk_eq
        (pos_and_lt_of_mem_halfResidues hn j.2).2 (pos_and_lt_of_mem_halfResidues hn k.2).2)
    · rintro rfl
      simp [a, uj, uk]
  rw [ite_eq_right ha_ne_neg1] at hsum_u
  rw [hsum_u] at hfold
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [hfold]
  by_cases hjk : j = k
  · rw [ite_eq_left (ha_eq_1.mpr hjk), ite_eq_left hjk]
    field_simp [hnC]; ring
  · rw [ite_eq_right (mt ha_eq_1.mp hjk), ite_eq_right hjk]
    ring

private lemma cosRootMatrix_mul_invCosRootMatrix_entry {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (j k : halfResidues n) :
    (cosRootMatrix n * invCosRootMatrix n) j k = if j = k then 1 else 0 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  let uj : (ZMod n)ˣ := halfResiduesUnit n j
  let uk : (ZMod n)ˣ := halfResiduesUnit n k
  let a : (ZMod n)ˣ := uj * uk⁻¹
  rw [Matrix.mul_apply]
  have hterm_eq (m : halfResidues n) :
      cosRootMatrix n j m * invCosRootMatrix n m k =
        (1 / (n : ℂ)) *
          ((zetaCyc n) ^ (((a * (halfResiduesUnit n m * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) +
           (zetaCyc n) ^
             (((-(a * (halfResiduesUnit n m * uk⁻¹)⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          ∑ v : (ZMod n)ˣ,
            (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
              (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
              (zetaCyc n) ^
                ((((halfResiduesUnit n m * uk⁻¹)⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
    simp only [cosRootMatrix_def, invCosRootMatrix_def, Matrix.of_apply]
    have hcast_c : ((modRep n ((j.1 : ℤ) * (invMod n m.1 : ℤ)) : ℕ) : ZMod n) =
        ((a * (halfResiduesUnit n m * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
      rw [natCast_modRep_zmod]
      simp [a, uj, uk, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
    have hc1 : (zetaCyc n) ^ (modRep n ((j.1 : ℤ) * (invMod n m.1 : ℤ)) : ℤ) =
        (zetaCyc n) ^ (((a * (halfResiduesUnit n m * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine zetaCyc_zpow_congr hn0 ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, hcast_c]
    have hc2 : (zetaCyc n) ^ (-(modRep n ((j.1 : ℤ) * (invMod n m.1 : ℤ)) : ℤ)) =
        (zetaCyc n) ^
          (((-(a * (halfResiduesUnit n m * uk⁻¹)⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine zetaCyc_zpow_congr hn0 ?_
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, hcast_c, Units.val_neg]
    rw [cosRoot_def, hc1, hc2, invCosRoot_eq_sum_units hn]
    let um : (ZMod n)ˣ := halfResiduesUnit n m * uk⁻¹
    have hmk_cast : ((modRep n ((m.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ) : ZMod n) =
        (um : ZMod n) := by
      rw [Int.cast_natCast, natCast_modRep_zmod]
      simp [um, uk, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
    rw [hmk_cast]
    have hsum_v :
        (∑ u : (ZMod n)ˣ,
          (((zmodDivCongrCount n ((um : ZMod n) * (u : ZMod n)) : ℚ) +
            (zmodDivCongrCount n (-(um : ZMod n) * (u : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
            (zetaCyc n) ^ ((u : ZMod n).val : ℤ)) =
        ∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
            (zetaCyc n) ^ (((um⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine Finset.sum_bij (fun u _ ↦ um * u) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun v _ ↦ ⟨um⁻¹ * v, Finset.mem_univ _, mul_inv_cancel_left um v⟩)
        (fun u _ ↦ ?_)
      simp [inv_mul_cancel_left, neg_mul]
    rw [hsum_v]
    dsimp only [um]
    ring
  let g : (ZMod n)ˣ → ℂ := fun u ↦
    ((zetaCyc n) ^ (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) +
     (zetaCyc n) ^ (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
    ∑ v : (ZMod n)ˣ,
      (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
        (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
        (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ)
  have hg_even : ∀ u : (ZMod n)ˣ, g (-u) = g u := by
    intro u
    dsimp only [g]
    have h1 : a * (-u)⁻¹ = -(a * u⁻¹) := by rw [inv_neg, mul_neg]
    have h2 : -(a * (-u)⁻¹) = a * u⁻¹ := by rw [h1, neg_neg]
    have hsum_neg :
        (∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
            (zetaCyc n) ^ ((((-u)⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ)) =
        ∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
            (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ) := by
      refine Finset.sum_bij (fun v _ ↦ -v) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
        (fun v _ ↦ ?_)
      have huv : (-u)⁻¹ * v = u⁻¹ * (-v) := by rw [inv_neg, neg_mul, mul_neg]
      simp only [Units.val_neg, neg_neg, huv]; ring
    rw [h2, h1, hsum_neg, add_comm]
  have hfold : 2 * ∑ m : halfResidues n, cosRootMatrix n j m * invCosRootMatrix n m k =
      (1 / (n : ℂ)) * ∑ u : (ZMod n)ˣ, g u := by
    simp_rw [hterm_eq, mul_assoc, ← Finset.mul_sum]
    have hshift_u : ∑ u : (ZMod n)ˣ, g u = ∑ u : (ZMod n)ˣ, g (u * uk⁻¹) :=
      (Fintype.sum_equiv (Equiv.mulRight uk⁻¹) _ _ fun _ ↦ rfl).symm
    rw [hshift_u, sum_units_eq_two_mul_sum_halfResidues hn (fun u ↦ g (u * uk⁻¹))
      (fun u ↦ by rw [neg_mul]; exact hg_even (u * uk⁻¹)), nsmul_eq_mul, Nat.cast_ofNat]
    dsimp only [g]
    ring
  have hsum_u : ∑ u : (ZMod n)ˣ, g u =
      2 * (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
        (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
         ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) +
      (rhoParity n : ℂ) * ∑ v : (ZMod n)ˣ,
        (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
         ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) := by
    dsimp only [g]
    conv_lhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ v : (ZMod n)ˣ, ∑ u : (ZMod n)ˣ,
          ((zetaCyc n) ^ (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) +
           (zetaCyc n) ^ (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
          ((((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
            (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ))) =
        ∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hadd_u :
          (∑ u : (ZMod n)ˣ,
            ((zetaCyc n) ^ (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) +
             (zetaCyc n) ^ (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n).val : ℤ)) *
            ((((zmodDivCongrCount n (v : ZMod n) : ℚ) +
              (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
              (zetaCyc n) ^ (((u⁻¹ * v : (ZMod n)ˣ) : ZMod n).val : ℤ))) =
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
          ((∑ u : (ZMod n)ˣ, ZMod.stdAddChar (((v : ZMod n) + (a : ZMod n)) * (u : ZMod n))) +
           (∑ u : (ZMod n)ˣ, ZMod.stdAddChar (((v : ZMod n) - (a : ZMod n)) * (u : ZMod n)))) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun u _ ↦ u⁻¹) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ inv_inj.mp h) (fun u _ ↦ ⟨u⁻¹, Finset.mem_univ _, inv_inv u⟩)
          (fun u _ ↦ ?_)
        simp only [zetaCyc_zpow_val_eq_stdAddChar]
        let c : ℂ := ((zmodDivCongrCount n (v : ZMod n) : ℚ) +
          (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n : ℂ)
        change (ZMod.stdAddChar ((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) +
            ZMod.stdAddChar ((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n)) *
            (c * ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
          c * ZMod.stdAddChar (((v : ZMod n) + (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) +
          c * ZMod.stdAddChar (((v : ZMod n) - (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n))
        have hdist :
            (ZMod.stdAddChar ((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) +
              ZMod.stdAddChar ((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n)) *
              (c * ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
            c * (ZMod.stdAddChar ((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) *
              ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) +
            c * (ZMod.stdAddChar ((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n) *
              ZMod.stdAddChar ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) := by ring
        rw [hdist, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        have hadd1 : (((a * u⁻¹ : (ZMod n)ˣ) : ZMod n) + ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
            ((v : ZMod n) + (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          simp only [Units.val_mul]; ring
        have hadd2 : (((-(a * u⁻¹) : (ZMod n)ˣ) : ZMod n) + ((u⁻¹ * v : (ZMod n)ˣ) : ZMod n)) =
            ((v : ZMod n) - (a : ZMod n)) * ((u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          simp only [Units.val_neg, Units.val_mul]; ring
        rw [hadd1, hadd2]
      rw [hadd_u, ← ZMod.ramanujanSum_eq_sum_units, ← ZMod.ramanujanSum_eq_sum_units]
    rw [hswap]
    have hsplit_v :
        (∑ v : (ZMod n)ˣ,
          (((zmodDivCongrCount n (v : ZMod n) : ℚ) +
            (zmodDivCongrCount n (-(v : ZMod n)) : ℚ) + rhoParity n) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
        (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) +
        (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (-(v : ZMod n)) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) +
        (rhoParity n : ℂ) * ∑ v : (ZMod n)ˣ,
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      push_cast; ring
    have hneg_v :
        (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (-(v : ZMod n)) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
        ∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
          (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
           ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) := by
      refine Finset.sum_bij (fun v _ ↦ -v) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ neg_inj.mp h) (fun v _ ↦ ⟨-v, Finset.mem_univ _, neg_neg v⟩)
        (fun v _ ↦ ?_)
      simp only [Units.val_neg]
      have hc1 : ZMod.ramanujanSum n (-(v : ZMod n) + (a : ZMod n)) =
          ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)) := by
        rw [← ZMod.ramanujanSum_neg]; congr 1; ring
      have hc2 : ZMod.ramanujanSum n (-(v : ZMod n) - (a : ZMod n)) =
          ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) := by
        rw [← ZMod.ramanujanSum_neg]; congr 1; ring
      rw [hc1, hc2]; ring
    rw [hsplit_v, hneg_v, ← two_mul]
  have hsum_q :
      (∑ v : (ZMod n)ˣ, (zmodDivCongrCount n (v : ZMod n) : ℂ) *
        (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
         ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
      ∑ q : n.divisors,
        if 3 ≤ q.1 then
          ZMod.ramanujanSum q.1 (1 + ((a : ZMod n).val : ZMod q.1)) +
            ZMod.ramanujanSum q.1 (1 + (((-a : (ZMod n)ˣ) : ZMod n).val : ZMod q.1))
        else 0 := by
    have hexp_cnt (v : (ZMod n)ˣ) :
        (zmodDivCongrCount n (v : ZMod n) : ℂ) =
          ∑ q : n.divisors,
            if 3 ≤ q.1 ∧ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)] then (1 : ℂ) else 0 := by
      rw [zmodDivCongrCount, Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort n.divisors]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hexp_cnt, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq3 : 3 ≤ q.1
    · rw [ite_eq_left hq3]
      have hqd : q.1 ∣ n := Nat.dvd_of_mem_divisors q.2
      have hsplit_q :
          (∑ v : (ZMod n)ˣ,
            (if 3 ≤ q.1 ∧ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)] then (1 : ℂ) else 0) *
              (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
               ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) =
          (∑ v ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
              (fun (v : (ZMod n)ˣ) ↦ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)]),
            ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n))) +
          (∑ v ∈ (Finset.univ : Finset (ZMod n)ˣ).filter
              (fun (v : (ZMod n)ˣ) ↦ ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD (q.1 : ℤ)]),
            ZMod.ramanujanSum n ((v : ZMod n) + ((-a : (ZMod n)ˣ) : ZMod n))) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Units.val_neg, ← sub_eq_add_neg, hq3, true_and]; split_ifs <;> ring
      rw [hsplit_q, sum_units_congr_one_ramanujanSum hsq hqd a,
        sum_units_congr_one_ramanujanSum hsq hqd (-a)]
    · rw [ite_eq_right hq3]
      simp [hq3]
  have hsum_q_split :
      (∑ q : n.divisors,
        if 3 ≤ q.1 then
          ZMod.ramanujanSum q.1 (1 + ((a : ZMod n).val : ZMod q.1)) +
            ZMod.ramanujanSum q.1 (1 + (((-a : (ZMod n)ˣ) : ZMod n).val : ZMod q.1))
        else 0) =
      (∑ q : n.divisors,
        if 3 ≤ q.1 then ZMod.ramanujanSum q.1 (1 + ((a : ZMod n).val : ZMod q.1)) else 0) +
      (∑ q : n.divisors,
        if 3 ≤ q.1 then
          ZMod.ramanujanSum q.1 (1 + (((-a : (ZMod n)ˣ) : ZMod n).val : ZMod q.1))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  have hsum_rho :
      (∑ v : (ZMod n)ˣ,
        (ZMod.ramanujanSum n ((v : ZMod n) + (a : ZMod n)) +
         ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n)))) = 2 := by
    have h1 := sum_units_congr_one_ramanujanSum hsq (one_dvd n) a
    have h2 := sum_units_congr_one_ramanujanSum hsq (one_dvd n) (-a)
    have hfilt_univ :
        ((Finset.univ : Finset (ZMod n)ˣ).filter fun (v : (ZMod n)ˣ) ↦
          ((v : ZMod n).val : ℤ) ≡ 1 [ZMOD ((1 : ℕ) : ℤ)]) = Finset.univ := by
      ext v; simp [Int.modEq_one]
    rw [hfilt_univ, ZMod.ramanujanSum_modOne] at h1 h2
    rw [Finset.sum_add_distrib, h1, show (∑ v : (ZMod n)ˣ,
      ZMod.ramanujanSum n ((v : ZMod n) - (a : ZMod n))) =
      ∑ v : (ZMod n)ˣ, ZMod.ramanujanSum n ((v : ZMod n) + ((-a : (ZMod n)ˣ) : ZMod n)) by
      refine Finset.sum_congr rfl fun v _ ↦ ?_; simp [sub_eq_add_neg], h2]
    norm_num
  rw [hsum_q, hsum_q_split, sum_filter_divisors_ramanujanSum a,
    sum_filter_divisors_ramanujanSum (-a), hsum_rho] at hsum_u
  have ha_ne_neg1 : (1 + (a : ZMod n)) ≠ 0 := by
    intro h0
    have ha_neg : (a : ZMod n) = -1 := eq_neg_of_add_eq_zero_right h0
    have hjk_neg : (j.1 : ZMod n) + (k.1 : ZMod n) = 0 := by
      have h1 : ((uj * uk⁻¹ : (ZMod n)ˣ) : ZMod n) * (uk : ZMod n) =
          (-1 : ZMod n) * (uk : ZMod n) := by
        rw [← ha_neg]
      rw [← Units.val_mul, inv_mul_cancel_right, neg_one_mul] at h1
      simp only [uj, uk, val_halfResiduesUnit] at h1
      rw [h1, neg_add_cancel]
    have hdvd : n ∣ j.1 + k.1 := (ZMod.natCast_eq_zero_iff _ n).mp (by simpa using hjk_neg)
    have := two_mul_lt_of_mem_halfResidues hn j.2
    have := two_mul_lt_of_mem_halfResidues hn k.2
    have := (pos_and_lt_of_mem_halfResidues hn j.2).1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have ha_eq_1 : (1 + ((-a : (ZMod n)ˣ) : ZMod n) = 0) ↔ j = k := by
    rw [Units.val_neg, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro h1
      have hjk_eq : (j.1 : ZMod n) = (k.1 : ZMod n) := by
        have h := congrArg (· * (uk : ZMod n)) h1.symm
        dsimp only [a] at h
        rw [one_mul, ← Units.val_mul, inv_mul_cancel_right] at h
        simpa [uj, uk, val_halfResiduesUnit] using h
      rw [ZMod.natCast_eq_natCast_iff] at hjk_eq
      exact Subtype.ext (Nat.ModEq.eq_of_lt_of_lt hjk_eq
        (pos_and_lt_of_mem_halfResidues hn j.2).2 (pos_and_lt_of_mem_halfResidues hn k.2).2)
    · rintro rfl; simp [a, uj, uk]
  rw [ite_eq_right ha_ne_neg1] at hsum_u
  have hrho_eq : 2 * (if Odd n then (1 : ℂ) else 2) = (rhoParity n : ℂ) := by
    rw [rhoParity_def]; split_ifs <;> push_cast <;> ring
  rw [hsum_u] at hfold
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [hfold]
  by_cases hjk : j = k
  · rw [ite_eq_left (ha_eq_1.mpr hjk), ite_eq_left hjk, ← hrho_eq]
    field_simp [hnC]; ring
  · rw [ite_eq_right (mt ha_eq_1.mp hjk), ite_eq_right hjk, ← hrho_eq]
    ring

/-- Right-inverse identity $S \cdot S^{-1} = I$ for square-free $n \ge 3$. -/
theorem sinRootMatrix_mul_invSinRootMatrix {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) :
    sinRootMatrix n * invSinRootMatrix n = 1 := by
  ext j k
  rw [sinRootMatrix_mul_invSinRootMatrix_entry hn hsq j k, Matrix.one_apply]

/-- Explicit matrix inverse $S^{-1} = \mathrm{invSinRootMatrix}\; n$ for square-free $n \ge 3$. -/
theorem invSinRootMatrix_eq_inv {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) :
    invSinRootMatrix n = (sinRootMatrix n)⁻¹ :=
  (Matrix.inv_eq_right_inv (sinRootMatrix_mul_invSinRootMatrix hn hsq)).symm

/-- Right-inverse identity $C \cdot C^{-1} = I$ for square-free $n \ge 3$. -/
theorem cosRootMatrix_mul_invCosRootMatrix {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) :
    cosRootMatrix n * invCosRootMatrix n = 1 := by
  ext j k
  rw [cosRootMatrix_mul_invCosRootMatrix_entry hn hsq j k, Matrix.one_apply]

/-- Explicit matrix inverse $C^{-1} = \mathrm{invCosRootMatrix}\; n$ for square-free $n \ge 3$. -/
theorem invCosRootMatrix_eq_inv {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) :
    invCosRootMatrix n = (cosRootMatrix n)⁻¹ :=
  (Matrix.inv_eq_right_inv (cosRootMatrix_mul_invCosRootMatrix hn hsq)).symm


end Papers.arxiv_2503_01349
