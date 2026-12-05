module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.MooreSquarefree
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Absolute Irreducibility of $F_{k, l}$

This module formalizes Lemma 3.3 (`\label{L3.1}` in `main.tex`)
from Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary
Multiplicative Inverse Function"* (`arXiv:2504.21805`):

* **`fklPoly_isAbsolutelyIrreducible`**: for $k \ge 2$, $l \ge 1$, and $u_0, \dots, u_{l-1} \in K$
  forming a basis of a non zero-sum subspace of a finite characteristic-$2$ field $K$, the
  polynomial $F_{k, l}(X_0, \dots, X_{k-1})$ is absolutely irreducible over $K$.

## Proof outline

Working over $L = \overline{K}$ in the univariate polynomial ring $R[X_0]$ where
$R = L[X_1, \dots, X_{k-1}]$ ($k = m + 1$, $m \ge 1$):

1. Via `MvPolynomial.mooreDetPoly_succ_eq`,
   $\Delta(X_0, \dots, X_m, u) = \Delta(X_1, \dots, X_m, u) \cdot S(X_0)$ where
   $S = \Phi_{\mathbb{F}_2, m+l}(X_0)$ has `S.Monic`, `S.natDegree = 2^(m+l)`, `S.coeff 0 = 0`,
   and `S.derivative = C Δ_m` in characteristic $2$.
2. Differentiating $\Delta_1 = \Delta_m S F$ using `derivative_finSuccEquiv_deltaSkipSpec` yields
   $S F' = \Delta_m (F + \Delta_m^2)$, which forces $F' = \Delta_m \cdot \mathrm{lc}(F)$ by degree
   comparison and hence $F = \mathrm{lc}(F) S + \Delta_m^2$.
3. Laplace expansion of `deltaSkipMatrix` along column $0$ at its highest-exponent row gives
   $\mathrm{lc}(F) = F_{m, l}$, establishing the Carlet–Hou expansion
   $F = F_{m, l} S + \Delta_m^2$ (eqs. `\eqref{3.4}`–`\eqref{3.7}`).
4. Since $F_{m, l}$ has positive total degree, is square-free (`squarefree_fklPoly`), and is
   coprime to $\Delta_m$ (`isRelPrime_fklPoly_deltaSpec`) in the UFD $R$, choosing any prime
   factor $p \mid F_{m, l}$ makes Eisenstein's criterion
   (`Polynomial.irreducible_of_eisenstein_criterion`) apply to `F.reverse`, proving irreducibility
   of $F$ over $L = \overline{K}$.

## Main declarations

* `Papers.arxiv_2504_21805.fklPoly_isAbsolutelyIrreducible`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 3, eqs. `\eqref{3.4}`–`\eqref{3.8}` & Lemma 3.3:
    `fklPoly_isAbsolutelyIrreducible`.

## Formalization Notes

None.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2504_21805

private lemma zmod_two_eq_zero_or_one' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma val_succAbove_one' {n : ℕ} (hn : 1 ≤ n) (q : Fin n) :
    ((⟨1, Nat.succ_le_succ hn⟩ : Fin (n + 1)).succAbove q : ℕ) =
      if (q : ℕ) = 0 then 0 else (q : ℕ) + 1 := by
  let p : Fin (n + 1) := ⟨1, Nat.succ_le_succ hn⟩
  by_cases hq : (q : ℕ) = 0
  · rw [ite_eq_left hq]
    have hlt : q.castSucc < p := by
      change (q : ℕ) < 1
      omega
    rw [Fin.succAbove_of_castSucc_lt p q hlt]
    exact hq
  · rw [ite_eq_right hq]
    have hle : p ≤ q.castSucc := by
      change 1 ≤ (q : ℕ)
      omega
    rw [Fin.succAbove_of_le_castSucc p q hle]
    rfl

private lemma irreducible_of_irreducible_reverse {R : Type*} [CommRing R] [IsDomain R]
    {F : Polynomial R} (hdeg : 0 < F.natDegree) (h0 : F.coeff 0 ≠ 0)
    (hrev : Irreducible F.reverse) : Irreducible F := by
  refine ⟨fun hU ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hU; omega, ?_⟩
  intro A B hFAB
  have hAB0 : A.coeff 0 * B.coeff 0 = F.coeff 0 := by
    simp only [Polynomial.coeff_zero_eq_eval_zero, hFAB, Polynomial.eval_mul]
  have hA0 : A.coeff 0 ≠ 0 := fun h ↦ h0 (by rw [← hAB0, h, zero_mul])
  have hB0 : B.coeff 0 ≠ 0 := fun h ↦ h0 (by rw [← hAB0, h, mul_zero])
  have hrev_mul : F.reverse = A.reverse * B.reverse := by
    rw [hFAB, Polynomial.reverse_mul_of_domain]
  have unit_of_rev : ∀ {G : Polynomial R}, G.coeff 0 ≠ 0 → IsUnit G.reverse → IsUnit G := by
    intro G hG0 hUG
    have hGd0 : G.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hUG
    have hGt0 : G.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hG0)
    have hGn0 : G.natDegree = 0 := by
      rw [Polynomial.natDegree_eq_reverse_natDegree_add_natTrailingDegree, hGd0, hGt0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hGn0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hGn0, Polynomial.reverse_C] at hUG
    exact hUG
  rcases hrev.isUnit_or_isUnit hrev_mul with hUA | hUB
  · exact Or.inl (unit_of_rev hA0 hUA)
  · exact Or.inr (unit_of_rev hB0 hUB)

private lemma rename_eRe_mooreDelta (m l : ℕ) :
    let eRe : Fin (m + 1 + l) ≃ Fin ((m + l) + 1) := finCongr (Nat.add_right_comm m 1 l)
    rename eRe (mooreDelta (m + 1 + l)) = MvPolynomial.mooreDetPoly (ZMod 2) ((m + l) + 1) := by
  intro eRe
  rw [mooreDelta_def, MvPolynomial.mooreDetPoly_def, MvPolynomial.mooreDetPoly_def,
    Matrix.frobeniusMooreDet_def, Matrix.frobeniusMooreDet_def,
    ← AlgHom.coe_toRingHom (rename eRe), RingHom.map_det, ← Matrix.det_reindex_self eRe]
  congr 1
  refine Matrix.ext fun r c ↦ ?_
  simp [Matrix.frobeniusMooreMatrix_apply, eRe]

private lemma finSuccEquiv_deltaSpec_eq {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (m l : ℕ) (u : Fin l → L) :
    let e := MvPolynomial.finSuccEquiv L m
    let φ := (specAlgHom m l u).toRingHom
    e (deltaSpec (m + 1) l u) =
      Polynomial.C (deltaSpec m l u) *
        (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).map φ := by
  classical
  have : CharP L 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) L)) 2
  intro e φ
  let eRe : Fin (m + 1 + l) ≃ Fin ((m + l) + 1) := finCongr (Nat.add_right_comm m 1 l)
  let toF : Fin ((m + l) + 1) → Fin ((m + l) + 1) :=
    fun i ↦ if _ : (i : ℕ) = m + l then 0 else ⟨(i : ℕ) + 1, by have := i.is_lt; omega⟩
  let invF : Fin ((m + l) + 1) → Fin ((m + l) + 1) :=
    fun i ↦ if _ : (i : ℕ) = 0 then Fin.last (m + l) else ⟨(i : ℕ) - 1, by have := i.is_lt; omega⟩
  let ψ : Equiv.Perm (Fin ((m + l) + 1)) :=
    { toFun := toF
      invFun := invF
      left_inv := fun i ↦ by
        have hi := i.is_lt
        refine Fin.ext ?_
        by_cases h : (i : ℕ) = m + l
        · have hto : toF i = 0 := by dsimp only [toF]; rw [dite_eq_left h]
          rw [hto]
          dsimp only [invF]
          rw [dite_eq_left (Fin.val_zero _), Fin.val_last, h]
        · have hto : toF i = ⟨(i : ℕ) + 1, by omega⟩ := by dsimp only [toF]; rw [dite_eq_right h]
          rw [hto]
          have h1 : ((⟨(i : ℕ) + 1, by omega⟩ : Fin ((m + l) + 1)) : ℕ) ≠ 0 := by simp
          dsimp only [invF]
          rw [dite_eq_right h1]
          simp
      right_inv := fun i ↦ by
        have hi := i.is_lt
        refine Fin.ext ?_
        by_cases h : (i : ℕ) = 0
        · have hinv : invF i = Fin.last (m + l) := by dsimp only [invF]; rw [dite_eq_left h]
          rw [hinv]
          dsimp only [toF]
          rw [dite_eq_left (Fin.val_last (m + l))]
          exact h.symm
        · have hinv : invF i = ⟨(i : ℕ) - 1, by omega⟩ := by dsimp only [invF]; rw [dite_eq_right h]
          rw [hinv]
          have h1 : ((⟨(i : ℕ) - 1, by omega⟩ : Fin ((m + l) + 1)) : ℕ) ≠ m + l := by
            simp; omega
          dsimp only [toF]
          rw [dite_eq_right h1]
          simp; omega }
  let σ : Equiv.Perm (Fin (m + 1 + l)) := eRe.trans (ψ.trans eRe.symm)
  have hmoore_sym :
      mooreDelta (m + 1 + l) =
        rename (eRe.symm) (rename ψ (MvPolynomial.mooreDetPoly (ZMod 2) ((m + l) + 1))) := by
    have h1 := rename_mooreDelta σ (k := m + 1 + l)
    have h2 := congrArg (rename eRe) h1
    rw [rename_eRe_mooreDelta m l] at h2
    have h3 : rename eRe (rename σ (mooreDelta (m + 1 + l))) =
        rename ψ (MvPolynomial.mooreDetPoly (ZMod 2) ((m + l) + 1)) := by
      rw [rename_rename, show (eRe : Fin (m + 1 + l) → Fin ((m + l) + 1)) ∘ σ = ψ ∘ eRe by
        ext i; simp [σ], ← rename_rename, rename_eRe_mooreDelta m l]
    rw [h3] at h2
    have h4 := congrArg (rename eRe.symm) h2
    conv_rhs at h4 =>
      rw [← rename_eRe_mooreDelta m l, rename_rename,
        show (eRe.symm : Fin ((m + l) + 1) → Fin (m + 1 + l)) ∘ eRe = id by ext i; simp,
        rename_id]
    exact h4.symm
  let Φ : MvPolynomial (Fin ((m + l) + 1)) (ZMod 2) →+* Polynomial (MvPolynomial (Fin m) L) :=
    (e.toRingEquiv.toRingHom.comp (specAlgHom (m + 1) l u).toRingHom).comp
      (rename eRe.symm).toRingHom
  have hΦ_apply : ∀ P : MvPolynomial (Fin ((m + l) + 1)) (ZMod 2),
      Φ P = e ((specAlgHom (m + 1) l u) (rename eRe.symm P)) := fun _ ↦ rfl
  have hΦ_zero : Φ (X 0) = Polynomial.X := by
    rw [hΦ_apply, rename_X]
    have h0 : eRe.symm (0 : Fin ((m + l) + 1)) = Fin.castAdd l (0 : Fin (m + 1)) := Fin.ext rfl
    rw [h0, specAlgHom_X_castAdd]
    dsimp only [e]
    rw [finSuccEquiv_X_zero]
  have hΦ_succ : ∀ j : Fin (m + l), Φ (X j.succ) = Polynomial.C (φ (X j)) := fun j ↦ by
    rw [hΦ_apply, rename_X]
    dsimp only [φ]
    change e ((specAlgHom (m + 1) l u) (X (eRe.symm j.succ))) =
      Polynomial.C (specAlgHom m l u (X j))
    rcases lt_or_ge (j : ℕ) m with hjm | hjm
    · have hj1 : eRe.symm j.succ = Fin.castAdd l (⟨(j : ℕ), hjm⟩ : Fin m).succ := Fin.ext rfl
      have hj2 : j = Fin.castAdd l ⟨(j : ℕ), hjm⟩ := Fin.ext rfl
      rw [hj1, specAlgHom_X_castAdd]
      dsimp only [e]
      rw [finSuccEquiv_X_succ]
      conv_rhs => rw [hj2, specAlgHom_X_castAdd]
    · obtain ⟨s, hs⟩ : ∃ s : Fin l, (j : ℕ) = m + (s : ℕ) :=
        ⟨⟨(j : ℕ) - m, by omega⟩, by simp; omega⟩
      have hj1 : eRe.symm j.succ = Fin.natAdd (m + 1) s := Fin.ext (by simp [eRe, hs]; omega)
      have hj2 : j = Fin.natAdd m s := Fin.ext (by simp [hs])
      rw [hj1, specAlgHom_X_natAdd]
      conv_rhs => rw [hj2, specAlgHom_X_natAdd]
      rw [← MvPolynomial.algebraMap_eq]
      dsimp only [e]
      rw [AlgEquiv.commutes,
        IsScalarTower.algebraMap_apply L (MvPolynomial (Fin m) L)
          (Polynomial (MvPolynomial (Fin m) L)),
        Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hΦ_rename_succ : Φ.comp (rename Fin.succ).toRingHom = Polynomial.C.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rcases zmod_two_eq_zero_or_one' c with rfl | rfl <;> simp
    · intro j
      change Φ (rename Fin.succ (X j)) = Polynomial.C (φ (X j))
      rw [rename_X]
      exact hΦ_succ j
  have hψ_castSucc : (ψ : Fin ((m + l) + 1) → Fin ((m + l) + 1)) ∘ Fin.castSucc = Fin.succ := by
    ext j
    have hj : (j.castSucc : ℕ) ≠ m + l := Nat.ne_of_lt j.is_lt
    change (toF j.castSucc : ℕ) = (j.succ : ℕ)
    dsimp only [toF]
    rw [dite_eq_right hj]
    rfl
  have hψ_last : ψ (Fin.last (m + l)) = 0 := by
    change toF (Fin.last (m + l)) = 0
    dsimp only [toF]
    rw [dite_eq_left (Fin.val_last (m + l))]
  have hprod_eq :
      Φ (rename ψ (MvPolynomial.mooreDetPoly (ZMod 2) ((m + l) + 1))) =
        Polynomial.C (deltaSpec m l u) *
          (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).map φ := by
    rw [MvPolynomial.mooreDetPoly_succ_eq (F := ZMod 2) (m + l), map_mul, map_mul,
      rename_rename, hψ_castSucc,
      show Φ (rename Fin.succ (mooreDetPoly (ZMod 2) (m + l))) =
          (Φ.comp (rename Fin.succ).toRingHom) (mooreDetPoly (ZMod 2) (m + l)) from rfl,
      hΦ_rename_succ, RingHom.comp_apply]
    congr 1
    · rw [deltaSpec_def, mooreDelta_def]
      rfl
    · rw [MvPolynomial.dicksonSubspacePoly_def, Polynomial.map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hchar2 : CharP (Polynomial (MvPolynomial (Fin m) L)) 2 := by
        have : CharP (MvPolynomial (Fin m) L) 2 := inferInstance
        exact inferInstance
      rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [map_add, rename_X, hψ_last, map_add, hΦ_zero]
      congr 1
      rw [map_sum, map_sum, map_sum φ, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases zmod_two_eq_zero_or_one' (v j) with hv | hv
      · simp [hv]
      · have hjψ : ψ j.castSucc = j.succ := congrFun hψ_castSucc j
        simp [hv, hjψ, hΦ_succ]
  rw [deltaSpec_def, hmoore_sym]
  exact hprod_eq

private lemma dicksonSubspacePoly_coeff_zero_eq_zero (m l : ℕ) :
    (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).coeff 0 = 0 := by
  have h0_dvd : Polynomial.X ∣ MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l) := by
    rw [MvPolynomial.dicksonSubspacePoly_def]
    have hmem : (0 : Fin (m + l) → ZMod 2) ∈ (Finset.univ : Finset (Fin (m + l) → ZMod 2)) :=
      Finset.mem_univ _
    have hfac := Finset.dvd_prod_of_mem
      (fun v : Fin (m + l) → ZMod 2 ↦
        (Polynomial.X -
          Polynomial.C (∑ j : Fin (m + l), v j • (X j : MvPolynomial (Fin (m + l)) (ZMod 2)))))
      hmem
    simpa using hfac
  obtain ⟨Q, hQ⟩ := h0_dvd
  rw [hQ, Polynomial.coeff_X_mul_zero]

private lemma dicksonSubspacePoly_derivative_eq_C_mooreDetPoly (m l : ℕ) (hm : 1 ≤ m) :
    (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).derivative =
      Polynomial.C (MvPolynomial.mooreDetPoly (ZMod 2) (m + l)) := by
  have hR : CharP (MvPolynomial (Fin (m + l)) (ZMod 2)) 2 := inferInstance
  have h2R : (2 : MvPolynomial (Fin (m + l)) (ZMod 2)) = 0 := by
    simpa using CharP.cast_eq_zero (MvPolynomial (Fin (m + l)) (ZMod 2)) 2
  rw [MvPolynomial.dicksonSubspacePoly_eq_X_pow_add_sum (ZMod 2) (m + l), ZMod.card,
    Polynomial.derivative_add, Polynomial.derivative_X_pow]
  have hlead : ((2 ^ (m + l) : ℕ) : MvPolynomial (Fin (m + l)) (ZMod 2)) = 0 := by
    have hpow : 2 ^ (m + l) = 2 * 2 ^ (m + l - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat, h2R, zero_mul]
  rw [hlead, map_zero, zero_mul, zero_add, Polynomial.derivative_sum]
  have hpos : 0 < m + l := by omega
  rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (m + l))]
  · rw [Fin.val_mk, pow_zero, pow_one, Polynomial.derivative_C_mul_X,
      MvPolynomial.dicksonInvariant_zero_eq_mooreDetPoly_pow (ZMod 2) hpos, ZMod.card,
      show 2 - 1 = 1 from rfl, pow_one, CharTwo.neg_eq, one_pow, one_mul]
  · intro i _ hne
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
    rw [Polynomial.derivative_C_mul_X_pow]
    have hpow : 2 ^ (i : ℕ) = 2 * 2 ^ ((i : ℕ) - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hc0 : ((2 ^ (i : ℕ) : ℕ) : MvPolynomial (Fin (m + l)) (ZMod 2)) = 0 := by
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat, h2R, zero_mul]
    rw [hc0, mul_zero, map_zero, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma leadingCoeff_finSuccEquiv_fklPoly {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (m l : ℕ) (hm : 1 ≤ m) (u : Fin l → L) (hΔ_ne : deltaSpec m l u ≠ 0)
    (hdeg_F : (MvPolynomial.finSuccEquiv L m (fklPoly (m + 1) l (by omega) u)).natDegree =
      2 ^ (m + l)) :
    (MvPolynomial.finSuccEquiv L m (fklPoly (m + 1) l (by omega) u)).leadingCoeff =
      fklPoly m l hm u := by
  classical
  have : CharP L 2 := charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) L)) 2
  set R := MvPolynomial (Fin m) L
  set e := MvPolynomial.finSuccEquiv L m
  let idx₁ : Fin (m + 1 + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
  let idx₁m : Fin (m + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
  let eRe : Fin (m + 1 + l) ≃ Fin ((m + l) + 1) := finCongr (Nat.add_right_comm m 1 l)
  let M : Matrix (Fin ((m + l) + 1)) (Fin ((m + l) + 1)) (Polynomial R) :=
    Matrix.of fun (r c : Fin ((m + l) + 1)) ↦
      e (specAlgHom (m + 1) l u (X (eRe.symm c) ^ (2 ^ (idx₁.succAbove (eRe.symm r) : ℕ))))
  have hdet_eq : e (deltaSkipSpec (m + 1) l idx₁ u) = M.det := by
    have hM :
        M =
          (e.toRingEquiv.toRingHom.comp (specAlgHom (m + 1) l u).toRingHom).mapMatrix
            ((Matrix.of fun (r j : Fin (m + 1 + l)) ↦
              (X j : MvPolynomial (Fin (m + 1 + l)) (ZMod 2)) ^
                (2 ^ (idx₁.succAbove r : ℕ))).reindex eRe eRe) := by
      refine Matrix.ext fun r c ↦ ?_
      rfl
    rw [hM, ← RingHom.map_det, Matrix.det_reindex_self, RingHom.comp_apply,
      deltaSkipSpec_def, mooreDeltaSkip_def]
    rfl
  have hcol0 : ∀ r : Fin ((m + l) + 1),
      M r 0 = Polynomial.X ^ (2 ^ (idx₁.succAbove (eRe.symm r) : ℕ)) := fun r ↦ by
    have h0 : eRe.symm (0 : Fin ((m + l) + 1)) = Fin.castAdd l (0 : Fin (m + 1)) := Fin.ext rfl
    dsimp only [M]
    rw [Matrix.of_apply, h0, map_pow, map_pow, specAlgHom_X_castAdd]
    dsimp only [e]
    rw [finSuccEquiv_X_zero]
  have hcol_succ : ∀ (r : Fin ((m + l) + 1)) (c' : Fin (m + l)),
      M r c'.succ =
        Polynomial.C (specAlgHom m l u (X c' ^ (2 ^ (idx₁.succAbove (eRe.symm r) : ℕ)))) :=
    fun r c' ↦ by
      dsimp only [M]
      rw [Matrix.of_apply, map_pow, map_pow, map_pow (specAlgHom m l u), Polynomial.C_pow]
      congr 1
      rcases lt_or_ge (c' : ℕ) m with hcm | hcm
      · have hc1 : eRe.symm c'.succ = Fin.castAdd l (⟨(c' : ℕ), hcm⟩ : Fin m).succ := Fin.ext rfl
        have hc2 : c' = Fin.castAdd l ⟨(c' : ℕ), hcm⟩ := Fin.ext rfl
        rw [hc1, specAlgHom_X_castAdd, finSuccEquiv_X_succ]
        conv_rhs => rw [hc2, specAlgHom_X_castAdd]
      · obtain ⟨s, hs⟩ : ∃ s : Fin l, (c' : ℕ) = m + (s : ℕ) :=
          ⟨⟨(c' : ℕ) - m, by omega⟩, by simp; omega⟩
        have hc1 : eRe.symm c'.succ = Fin.natAdd (m + 1) s := Fin.ext (by simp [eRe, hs]; omega)
        have hc2 : c' = Fin.natAdd m s := Fin.ext (by simp [hs])
        rw [hc1, specAlgHom_X_natAdd]
        conv_rhs => rw [hc2, specAlgHom_X_natAdd]
        rw [← MvPolynomial.algebraMap_eq, e.commutes,
          IsScalarTower.algebraMap_apply L R (Polynomial R),
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hcoeff_det :
      (e (deltaSkipSpec (m + 1) l idx₁ u)).coeff (2 ^ (m + l + 1)) =
        deltaSkipSpec m l idx₁m u := by
    rw [hdet_eq, Matrix.det_succ_column M 0, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Fin.last (m + l))]
    · have hsign :
          (-1 : Polynomial R) ^ ((Fin.last (m + l) : Fin ((m + l) + 1)) +
            (0 : Fin ((m + l) + 1)) : ℕ) = 1 := by
        rw [CharTwo.neg_eq, one_pow]
      have hne0_last : (eRe.symm (Fin.last (m + l)) : ℕ) ≠ 0 := by
        simp only [eRe]
        change m + l ≠ 0
        omega
      have hidx_last : (idx₁.succAbove (eRe.symm (Fin.last (m + l))) : ℕ) = m + l + 1 := by
        rw [val_succAbove_one' (by omega), ite_eq_right hne0_last]
        simp [eRe]
      have hsub_last :
          (M.submatrix (Fin.last (m + l)).succAbove (0 : Fin ((m + l) + 1)).succAbove).det =
            Polynomial.C (deltaSkipSpec m l idx₁m u) := by
        rw [deltaSkipSpec_def, mooreDeltaSkip_def,
          ← AlgHom.coe_toRingHom (specAlgHom m l u), RingHom.map_det, RingHom.map_det Polynomial.C]
        congr 1
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, hcol_succ,
          RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom, Matrix.of_apply]
        congr 3
        have ha : (eRe.symm a.castSucc : ℕ) = (a : ℕ) := rfl
        by_cases ha0 : (a : ℕ) = 0
        · have he0 : (eRe.symm a.castSucc : ℕ) = 0 := ha.trans ha0
          rw [val_succAbove_one' (by omega), val_succAbove_one' (by omega), ite_eq_left he0,
            ite_eq_left ha0]
        · have he0 : (eRe.symm a.castSucc : ℕ) ≠ 0 := fun h ↦ ha0 (ha.symm.trans h)
          rw [val_succAbove_one' (by omega), val_succAbove_one' (by omega), ite_eq_right he0,
            ite_eq_right ha0, ha]
      rw [hsign, one_mul, hcol0, hidx_last, hsub_last, mul_comm, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro r _ hrne
      have hsign :
          (-1 : Polynomial R) ^ ((r : Fin ((m + l) + 1)) +
            (0 : Fin ((m + l) + 1)) : ℕ) = 1 := by
        rw [CharTwo.neg_eq, one_pow]
      have hsubC : ∃ d : R,
          (M.submatrix r.succAbove (0 : Fin ((m + l) + 1)).succAbove).det = Polynomial.C d := by
        refine ⟨(Matrix.of fun a b : Fin (m + l) ↦
          specAlgHom m l u
            (X b ^ (2 ^ (idx₁.succAbove (eRe.symm (r.succAbove a)) : ℕ)))).det, ?_⟩
        rw [RingHom.map_det Polynomial.C]
        congr 1
        refine Matrix.ext fun a b ↦ ?_
        simp [hcol_succ]
      obtain ⟨d, hd⟩ := hsubC
      have hr_lt : (r : ℕ) < m + l := by
        have := r.is_lt
        have : (r : ℕ) ≠ m + l := fun h ↦ hrne (Fin.ext (by simpa using h))
        omega
      have hexp_le : (idx₁.succAbove (eRe.symm r) : ℕ) ≤ m + l := by
        have he_lt : (eRe.symm r : ℕ) < m + l := by simpa [eRe] using hr_lt
        rw [val_succAbove_one' (by omega)]
        split_ifs <;> omega
      have hpow_lt : 2 ^ (idx₁.succAbove (eRe.symm r) : ℕ) < 2 ^ (m + l + 1) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      rw [hsign, one_mul, hcol0, hd, mul_comm, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (Nat.ne_of_gt hpow_lt)]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  set F := e (fklPoly (m + 1) l (by omega) u)
  set S := (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).map (specAlgHom m l u).toRingHom
  have hS_monic : S.Monic := (MvPolynomial.monic_dicksonSubspacePoly (ZMod 2) (m + l)).map _
  have hS_deg : S.natDegree = 2 ^ (m + l) := by
    have hP_deg : (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).natDegree = 2 ^ (m + l) := by
      rw [Polynomial.natDegree_eq_of_degree_eq_some
        (MvPolynomial.degree_dicksonSubspacePoly (ZMod 2) (m + l)), ZMod.card]
    refine le_antisymm (Polynomial.natDegree_map_le.trans_eq hP_deg) ?_
    rw [← hP_deg]
    refine Polynomial.le_natDegree_of_ne_zero ?_
    dsimp only [S]
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff,
      (MvPolynomial.monic_dicksonSubspacePoly (ZMod 2) (m + l)).leadingCoeff, map_one]
    exact one_ne_zero
  have hCS_natDeg : (Polynomial.C (deltaSpec m l u) * S).natDegree = 2 ^ (m + l) := by
    rw [Polynomial.natDegree_C_mul hΔ_ne, hS_deg]
  have hCS_lc : (Polynomial.C (deltaSpec m l u) * S).leadingCoeff = deltaSpec m l u := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hS_monic.leadingCoeff, mul_one]
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_F
    exact absurd hdeg_F (Nat.ne_of_lt (by positivity))
  have hprod_deg : (Polynomial.C (deltaSpec m l u) * S * F).natDegree = 2 ^ (m + l + 1) := by
    have hCS_ne : Polynomial.C (deltaSpec m l u) * S ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hΔ_ne) hS_monic.ne_zero
    rw [Polynomial.natDegree_mul hCS_ne hF_ne, hCS_natDeg, hdeg_F, ← two_mul, pow_succ']
  have hfac_e : e (deltaSkipSpec (m + 1) l idx₁ u) = Polynomial.C (deltaSpec m l u) * S * F := by
    rw [deltaSkipSpec_one_eq (m + 1) l (by omega) u, map_mul, finSuccEquiv_deltaSpec_eq m l u]
  have hcoeff_prod :
      (Polynomial.C (deltaSpec m l u) * S * F).coeff (2 ^ (m + l + 1)) =
        deltaSpec m l u * F.leadingCoeff := by
    rw [← hprod_deg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul, hCS_lc]
  rw [hfac_e, hcoeff_prod, deltaSkipSpec_one_eq m l hm u] at hcoeff_det
  exact mul_left_cancel₀ hΔ_ne hcoeff_det

/-- **Lemma 3.3**: for $k \ge 2$, $l \ge 1$, and a basis $u_0, \dots, u_{l-1}$
of a non zero-sum $\mathbb{F}_2$-subspace of a finite characteristic-$2$ field $K$, the polynomial
$F_{k, l}(X_0, \dots, X_{k-1})$ is absolutely irreducible over $K$. -/
theorem fklPoly_isAbsolutelyIrreducible {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) {u : Fin l → K}
    (hu_li : LinearIndependent (ZMod 2) u)
    (hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u))) :
    (fklPoly k l (by omega) u).IsAbsolutelyIrreducible := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  let L := AlgebraicClosure K
  have hK_inj : Function.Injective ((algebraMap K L).comp (algebraMap (ZMod 2) K)) :=
    (RingHom.injective (algebraMap K L)).comp (RingHom.injective (algebraMap (ZMod 2) K))
  let _ : CharP L 2 := charP_of_injective_ringHom hK_inj 2
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  let uL : Fin l → L := algebraMap K L ∘ u
  have huL_li : LinearIndependent (ZMod 2) uL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : algebraMap K L (∑ i : Fin l, c i • u i) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
      rw [Algebra.smul_def, map_mul]
      have hcomm : algebraMap K L (algebraMap (ZMod 2) K (c i)) = algebraMap (ZMod 2) L (c i) := by
        rcases zmod_two_eq_zero_or_one' (c i) with hci | hci <;> simp [hci]
      rw [hcomm, ← Algebra.smul_def]
      rfl
    exact Fintype.linearIndependent_iff.mp hu_li c
      ((algebraMap K L).injective (hc'.trans (map_zero _).symm))
  rw [MvPolynomial.isAbsolutelyIrreducible_iff, map_fklPoly]
  set R := MvPolynomial (Fin m) L
  set e := MvPolynomial.finSuccEquiv L m
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  set F : Polynomial R := e (fklPoly (m + 1) l (by omega) uL)
  set Δm : R := deltaSpec m l uL
  set Fm : R := fklPoly m l hm uL
  set S : Polynomial R :=
    (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).map (specAlgHom m l uL).toRingHom
  have : CharP R 2 := inferInstance
  have : CharP (Polynomial R) 2 := inferInstance
  have hΔm_ne : Δm ≠ 0 := (totalDegree_deltaSpec m l huL_li).1
  have hS_monic : S.Monic := (MvPolynomial.monic_dicksonSubspacePoly (ZMod 2) (m + l)).map _
  have hS_deg : S.natDegree = 2 ^ (m + l) := by
    have hP_deg : (MvPolynomial.dicksonSubspacePoly (ZMod 2) (m + l)).natDegree = 2 ^ (m + l) := by
      rw [Polynomial.natDegree_eq_of_degree_eq_some
        (MvPolynomial.degree_dicksonSubspacePoly (ZMod 2) (m + l)), ZMod.card]
    refine le_antisymm (Polynomial.natDegree_map_le.trans_eq hP_deg) ?_
    rw [← hP_deg]
    refine Polynomial.le_natDegree_of_ne_zero ?_
    dsimp only [S]
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff,
      (MvPolynomial.monic_dicksonSubspacePoly (ZMod 2) (m + l)).leadingCoeff, map_one]
    exact one_ne_zero
  have hS0 : S.coeff 0 = 0 := by
    dsimp only [S]
    rw [Polynomial.coeff_map, dicksonSubspacePoly_coeff_zero_eq_zero m l, map_zero]
  have hS_deriv : S.derivative = Polynomial.C Δm := by
    dsimp only [S, Δm]
    rw [Polynomial.derivative_map, dicksonSubspacePoly_derivative_eq_C_mooreDetPoly m l hm,
      Polynomial.map_C]
    congr 1
    rw [deltaSpec_def, mooreDelta_def]
    rfl
  have hF_deg0 : (fklPoly (m + 1) l (by omega) uL).degreeOf 0 = 2 ^ (m + l) := by
    have hmap : fklPoly (m + 1) l (by omega) uL =
        (fklPoly (m + 1) l (by omega) u).map (algebraMap K L) :=
      (map_fklPoly (algebraMap K L) (m + 1) l (by omega) u).symm
    rw [hmap, degreeOf_eq_sup,
      MvPolynomial.support_map_of_injective _ (RingHom.injective (algebraMap K L)),
      ← degreeOf_eq_sup, degreeOf_fklPoly (by omega) hl hu_li hu_nz 0]
    congr 1
    omega
  have hF_natDeg : F.natDegree = 2 ^ (m + l) := by
    dsimp only [F, e]
    rw [MvPolynomial.natDegree_finSuccEquiv, hF_deg0]
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hF_natDeg
    exact absurd hF_natDeg (Nat.ne_of_lt (by positivity))
  have hF_lc_pos : 0 < F.natDegree := by
    rw [hF_natDeg]
    positivity
  have hdiff_eq : Polynomial.C Δm * (F + Polynomial.C (Δm ^ 2)) = S * F.derivative := by
    let idx₁ : Fin (m + 1 + l + 1) := ⟨1, Nat.succ_le_succ (by omega)⟩
    have h1 : e (deltaSkipSpec (m + 1) l idx₁ uL) = Polynomial.C Δm * S * F := by
      rw [deltaSkipSpec_one_eq (m + 1) l (by omega) uL, map_mul, finSuccEquiv_deltaSpec_eq m l uL]
    have h2 := congrArg Polynomial.derivative h1
    rw [derivative_finSuccEquiv_deltaSkipSpec m l uL, mul_assoc, Polynomial.derivative_C_mul,
      Polynomial.derivative_mul, hS_deriv] at h2
    change Polynomial.C (Δm ^ 4) = Polynomial.C Δm * (Polynomial.C Δm * F + S * F.derivative) at h2
    have hpow4 : Polynomial.C (Δm ^ 4) = Polynomial.C Δm * Polynomial.C (Δm ^ 3) := by
      rw [← Polynomial.C_mul, show Δm * Δm ^ 3 = Δm ^ 4 by ring]
    rw [hpow4] at h2
    have h3 : Polynomial.C (Δm ^ 3) = Polynomial.C Δm * F + S * F.derivative :=
      mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hΔm_ne) h2
    have h3' : S * F.derivative = Polynomial.C (Δm ^ 3) + Polynomial.C Δm * F := by
      conv_rhs =>
        rw [h3, add_comm (Polynomial.C Δm * F), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [h3', show Polynomial.C (Δm ^ 3) = Polynomial.C Δm * Polynomial.C (Δm ^ 2) by
      rw [← Polynomial.C_mul, show Δm * Δm ^ 2 = Δm ^ 3 by ring], ← mul_add, add_comm]
  have hF_add_deg : (F + Polynomial.C (Δm ^ 2)).natDegree = 2 ^ (m + l) := by
    rw [Polynomial.natDegree_add_C, hF_natDeg]
  have hF_add_ne : F + Polynomial.C (Δm ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hF_add_deg
    exact absurd hF_add_deg (Nat.ne_of_lt (by positivity))
  have hF_add_lc : (F + Polynomial.C (Δm ^ 2)).leadingCoeff = F.leadingCoeff := by
    rw [add_comm]
    exact Polynomial.leadingCoeff_add_of_degree_lt (by
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_eq_natDegree hF_ne, hF_natDeg]
      exact Nat.cast_lt.mpr (by positivity))
  have hF_deriv_ne : F.derivative ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdiff_eq
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hΔm_ne) hF_add_ne hdiff_eq
  have hF_deriv_deg : F.derivative.natDegree = 0 := by
    have hdeg_eq := congrArg Polynomial.natDegree hdiff_eq
    rw [Polynomial.natDegree_C_mul hΔm_ne, hF_add_deg,
      Polynomial.natDegree_mul hS_monic.ne_zero hF_deriv_ne, hS_deg] at hdeg_eq
    omega
  have hF_deriv_eq : F.derivative = Polynomial.C (Δm * F.leadingCoeff) := by
    have hc : ∃ c₀ : R, F.derivative = Polynomial.C c₀ :=
      ⟨F.derivative.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hF_deriv_deg⟩
    obtain ⟨c₀, hc₀⟩ := hc
    have hlc := congrArg Polynomial.leadingCoeff hdiff_eq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hF_add_lc,
      hc₀, Polynomial.leadingCoeff_mul, hS_monic.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlc
    rw [hc₀, hlc]
  have hF_lc_eq : F.leadingCoeff = Fm :=
    leadingCoeff_finSuccEquiv_fklPoly m l hm uL hΔm_ne hF_natDeg
  have hF_eq : F = Polynomial.C Fm * S + Polynomial.C (Δm ^ 2) := by
    rw [hF_deriv_eq, hF_lc_eq, Polynomial.C_mul, mul_left_comm S] at hdiff_eq
    have hcancel := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hΔm_ne) hdiff_eq
    have h4 : F = Polynomial.C Fm * S + Polynomial.C (Δm ^ 2) := by
      have := congrArg (· + Polynomial.C (Δm ^ 2)) hcancel
      simpa [mul_comm, add_assoc, CharTwo.add_self_eq_zero] using this
    exact h4
  have hFm_totDeg : Fm.totalDegree = 2 ^ (m + l) - 2 ^ l := by
    have hmap : Fm = (fklPoly m l hm u).map (algebraMap K L) :=
      (map_fklPoly (algebraMap K L) m l hm u).symm
    rw [hmap, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (RingHom.injective (algebraMap K L)),
      ← MvPolynomial.totalDegree, (totalDegree_fklPoly hm hl hu_li hu_nz).2]
  have hFm_pos : 0 < Fm.totalDegree := by
    rw [hFm_totDeg]
    have hlt : 2 ^ l < 2 ^ (m + l) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hFm_ne : Fm ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.totalDegree_zero] at hFm_pos
    omega
  have hFm_not_unit : ¬ IsUnit Fm := by
    intro hU
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hU.dvd one_ne_zero
    rw [MvPolynomial.totalDegree_one] at hle
    omega
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hFm_not_unit hFm_ne
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  let P : Ideal R := Ideal.span {p}
  have hP : P.IsPrime := (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hF_c0 : F.coeff 0 = Δm ^ 2 := by
    rw [hF_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, hS0, mul_zero, zero_add,
      Polynomial.coeff_C_zero]
  have hF_rev_deg : F.reverse.natDegree = 2 ^ (m + l) := by
    have ht : F.natTrailingDegree = 0 :=
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hF_c0]; exact pow_ne_zero 2 hΔm_ne))
    have hdeg := Polynomial.natDegree_eq_reverse_natDegree_add_natTrailingDegree F
    rw [ht, add_zero] at hdeg
    rw [← hdeg, hF_natDeg]
  have hfd0 : 0 < F.reverse.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.reverse_eq_zero.not.mpr hF_ne), hF_rev_deg]
    exact Nat.cast_lt.mpr (by positivity)
  have hfl : F.reverse.leadingCoeff ∉ P := by
    rw [Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff_eq_coeff_zero (by rw [hF_c0]; exact pow_ne_zero 2 hΔm_ne), hF_c0]
    intro hmem
    have hdvd_sq : p ∣ Δm ^ 2 := Ideal.mem_span_singleton.mp hmem
    have hdvd : p ∣ Δm := hp_prime.dvd_of_dvd_pow hdvd_sq
    exact hp_irr.not_isUnit (isRelPrime_fklPoly_deltaSpec hm l huL_li hp_dvd hdvd)
  have hfP : ∀ n : ℕ, (n : WithBot ℕ) < F.reverse.degree → F.reverse.coeff n ∈ P := by
    intro n hn
    have hrev_ne : F.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hF_ne
    rw [Polynomial.degree_eq_natDegree hrev_ne, Nat.cast_lt, hF_rev_deg] at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [hF_natDeg]; omega), hF_natDeg]
    have hdiff_pos : 0 < 2 ^ (m + l) - n := by omega
    rw [hF_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      ite_eq_right (Nat.ne_of_gt hdiff_pos), add_zero]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left hp_dvd _)
  have h0 : F.reverse.coeff 0 ∉ P ^ 2 := by
    rw [Polynomial.coeff_zero_reverse, hF_lc_eq, show P ^ 2 = Ideal.span {p ^ 2} from
      Ideal.span_singleton_pow p 2, Ideal.mem_span_singleton]
    intro hdvd_sq
    rw [sq] at hdvd_sq
    exact hp_irr.not_isUnit (squarefree_fklPoly hm l huL_li p hdvd_sq)
  have hu : F.reverse.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have hr0 : r ∣ Fm := by
      have := hr 0
      simpa [Polynomial.coeff_zero_reverse, hF_lc_eq] using this
    have hr_lc : r ∣ Δm ^ 2 := by
      have := hr F.reverse.natDegree
      rw [← Polynomial.leadingCoeff, Polynomial.reverse_leadingCoeff,
        Polynomial.trailingCoeff_eq_coeff_zero (by rw [hF_c0]; exact pow_ne_zero 2 hΔm_ne),
        hF_c0] at this
      exact this
    have hrel_sq : _root_.IsRelPrime Fm (Δm ^ 2) :=
      (isRelPrime_fklPoly_deltaSpec hm l huL_li).pow_right
    exact hrel_sq hr0 hr_lc
  have hrev_irr : Irreducible F.reverse :=
    Polynomial.irreducible_of_eisenstein_criterion hP hfl hfP hfd0 h0 hu
  exact irreducible_of_irreducible_reverse hF_lc_pos
    (by change F.coeff 0 ≠ 0; rw [hF_c0]; exact pow_ne_zero 2 hΔm_ne) hrev_irr

end Papers.arxiv_2504_21805
