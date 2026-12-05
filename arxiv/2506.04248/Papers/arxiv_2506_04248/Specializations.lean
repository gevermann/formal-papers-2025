module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, "A New
   $q$-Heisenberg Algebra", arXiv:2506.04248 (v1), https://arxiv.org/abs/2506.04248. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Papers.arxiv_2506_04248.DeformedAlgebras
public import Papers.arxiv_2506_04248.EnvelopingAndGeneralized
public import Papers.arxiv_2506_04248.GaddisOre
public import Papers.arxiv_2506_04248.NewQHeisenberg
public import Papers.arxiv_2506_04248.OreExtensions
public import Papers.arxiv_2506_04248.SchmudgenAlgebra
public import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Specializations of the New $q$-$\hbar$ Heisenberg Algebra and Nontriviality Witnesses

This module formalizes Remark 2.2, Examples 2.4–2.7, and Table 1
of Julio Cesar Jaramillo Quiceno, *A New $q$-Heisenberg Algebra* (`arXiv:2506.04248v1`),
proving how the canonical Heisenberg algebra, Wess's $q$-deformed Heisenberg algebra, Schmüdgen's
$q$-Heisenberg algebra, Wess and Schwenk's $q$-Heisenberg algebra over the quantum plane, and
Aref'eva–Volovich's $q$-$\hbar$ Heisenberg algebras arise as parameter specializations of
`NewQHeisenbergAlgebra`. It also establishes joint non-vacuity and nontriviality (`Nontrivial`) on
concrete operator, Hilbert-space, and Ore-extension models under standard Lean axioms, together
with counterexamples for compiled-TeX discrepancies in Remark 2.2, Example 2.6, and Table 1.

## Main declarations

* `Papers.arxiv_2506_04248.classic_heisenberg_spec_xp`, `classic_heisenberg_spec_xp_one`,
  `classic_heisenberg_spec_xy`, `classic_heisenberg_spec_yp`, `classic_comm_spec_xy`,
  `newQHeisenbergToCanonical`, `weylUnitToNewQHeisenberg`: specialization identities and algebra
  homomorphisms recovering the canonical Heisenberg relations (Remark 2.2, Table 1 Row 2), plus
  `nontrivial_canonicalHeisenberg`, `nontrivial_newQHeisenberg_canonical`,
  `nontrivial_newQHeisenberg_canonical_one`, and `exists_canonicalHeisenbergRep` on
  `lp (fun _ : ℕ => ℂ) 2`.
* `Papers.arxiv_2506_04248.wess_spec_xp`, `wess_spec_xy`, `wess_spec_yp`, `wess_spec_yp_any_l`,
  `newQHeisenbergToWessOre`, `newQHeisenbergToWess`, `nontrivial_newQHeisenberg_wess`:
  specialization identities, homomorphisms, and nontriviality recovering Wess's algebra
  $\mathcal{H}_1^W$ (Example 2.4, Table 1 Rows 4–5).
* `Papers.arxiv_2506_04248.schmudgen_spec_yp`, `schmudgen_spec_yp_any_l`, `schmudgen_spec_xy`,
  `schmudgen_spec_xp_pos`, `schmudgen_spec_xp_neg`, `nontrivial_newQHeisenberg_schmudgen`,
  `nontrivial_newQHeisenberg_schmudgen_pos`: specialization identities and nontriviality recovering
  Schmüdgen's algebra $\mathcal{H}^{SCH}$ (Example 2.5, Table 1 Rows 6–8).
* `Papers.arxiv_2506_04248.wessSchwenkToNewQHeisenberg`, `newQHeisenbergToWessSchwenk`,
  `nontrivial_newQHeisenberg_wessSchwenk`, `nontrivial_newQHeisenbergReal_wessSchwenk`:
  specialization homomorphisms and nontriviality for Wess–Schwenk's algebra (Example 2.6, Table 1
  Rows 10–12).
* `Papers.arxiv_2506_04248.arefevaVolovichToNewQHeisenberg`, `newQHeisenbergToArefevaVolovich`,
  `arefevaVolovichQuantToNewQHeisenberg`, `newQHeisenbergToArefevaVolovichQuant`,
  `nontrivial_newQHeisenberg_arefevaVolovich`, `nontrivial_newQHeisenberg_arefevaVolovichQuant`:
  specialization homomorphisms and nontriviality recovering Aref'eva–Volovich's $q$-$\hbar$
  algebra and $q$-$\hbar$ quantization (Example 2.7, Table 1 Row 13).
* `Papers.arxiv_2506_04248.counterexample_newQHeisenberg_canonical_not_comm`,
  `counterexample_example2_6_l_eq_zero`, `counterexample_table1_row1`,
  `counterexample_table1_row2`, and `counterexample_table1_row3`: compiling counterexamples on
  nontrivial algebra carriers for compiled-TeX discrepancies in Remark 2.2, Example 2.6, and
  Table 1 Rows 1–3.

## Source correspondence

* Section 2: Remark 2.2 (lines 651–653), Example 2.4 (lines 668–706), Example 2.5 (lines
  707–752), Example 2.6 (lines 754–796), Example 2.7 (lines 797–835), and Table 1
  (`\label{tab:heisenberg_algebras}`, lines 846–876).

## Formalization Notes

* Documents and disproves the missing 3-mode position-commutativity in Remark 2.2 (line 652), the
  parameter discrepancy in Example 2.6 (line 761, $l = 0$ vs. $l = -1$), and Table 1 Rows 1, 2,
  and 3 (lines 852–854).
-/

public section

namespace Papers.arxiv_2506_04248

open Complex Polynomial Cardinal TauCeti

section Remark2_2_Canonical

/-- Dynamical function $\Psi(\alpha, \lambda, \beta) = \delta_{\alpha, \beta}$ recovering the
3-mode canonical Heisenberg relations at $q = 1, n = l = m = 1$ (Remark 2.2). -/
noncomputable def canonicalPsi :
    Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
  fun α _ β => algebraMap ℂ _ (if α = β then 1 else 0)

/-- Remark 2.2 (eq. (39) at $n = 1, q = 1, \Psi = \delta_{\alpha,\beta}$):
$\hat{x}_\alpha \hat{p}_\beta - \hat{p}_\beta \hat{x}_\alpha = i\hbar\delta_{\alpha,\beta}$. -/
theorem classic_heisenberg_spec_xp (ℏ : ℂ) (α lam β : Fin 3) :
    NewQHeisenbergAlgebra.hx (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
        (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) α *
      NewQHeisenbergAlgebra.hp β -
    NewQHeisenbergAlgebra.hp β * NewQHeisenbergAlgebra.hx α =
      algebraMap ℂ _ (I * ℏ * if α = β then 1 else 0) := by
  have h := NewQHeisenbergAlgebra.rel_xp_one (q := 1) (ℏ := ℏ) (l := 1) (m := 1)
    (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) α lam β
  rw [one_smul, canonicalPsi, AlgHom.commutes, Algebra.smul_def, ← map_mul] at h
  exact h

/-- Remark 2.2 (eq. (39) at $n = 1, q = 1, \Psi = 1$):
$\hat{x}_\alpha \hat{p}_\beta - \hat{p}_\beta \hat{x}_\alpha = i\hbar$. -/
theorem classic_heisenberg_spec_xp_one (ℏ : ℂ) (α lam β : Fin 3) :
    NewQHeisenbergAlgebra.hx (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
        (Ψ := fun _ _ _ => 1) (piFn := 0) (Φ := 0) α *
      NewQHeisenbergAlgebra.hp β -
    NewQHeisenbergAlgebra.hp β * NewQHeisenbergAlgebra.hx α =
      algebraMap ℂ _ (I * ℏ) := by
  have h := NewQHeisenbergAlgebra.rel_xp_one (q := 1) (ℏ := ℏ) (l := 1) (m := 1)
    (Ψ := fun _ _ _ => 1) (piFn := 0) (Φ := 0) α lam β
  rw [one_smul, map_one, ← Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- Remark 2.2 (eq. (40) at $m = 1, q = 1, \Pi = 0$):
$\hat{x}_\alpha \hat{y}_\lambda - \hat{y}_\lambda \hat{x}_\alpha = 0$. -/
theorem classic_heisenberg_spec_xy (ℏ : ℂ) (α lam β : Fin 3) :
    NewQHeisenbergAlgebra.hx (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
        (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) α *
      NewQHeisenbergAlgebra.hy lam -
    NewQHeisenbergAlgebra.hy lam * NewQHeisenbergAlgebra.hx α = 0 := by
  have h := NewQHeisenbergAlgebra.rel_xy (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
    (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) α lam β
  simpa using h

/-- Remark 2.2 (eq. (41) at $l = 1, q = 1, \Phi = 0$):
$\hat{y}_\lambda \hat{p}_\beta - \hat{p}_\beta \hat{y}_\lambda = 0$. -/
theorem classic_heisenberg_spec_yp (ℏ : ℂ) (α lam β : Fin 3) :
    NewQHeisenbergAlgebra.hy (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
        (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) lam *
      NewQHeisenbergAlgebra.hp β -
    NewQHeisenbergAlgebra.hp β * NewQHeisenbergAlgebra.hy lam = 0 := by
  have h := NewQHeisenbergAlgebra.rel_yp (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
    (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) α lam β
  simpa using h

/-- Table 1 Row 2 (line 853, eq. (40) at $m = 0, \Pi = 0$ for arbitrary $q$):
$\hat{x}_\alpha \hat{y}_\lambda - \hat{y}_\lambda \hat{x}_\alpha = 0$. -/
theorem classic_comm_spec_xy (q ℏ : ℂ) (n l : ℤ)
    (Ψ Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) (α lam β : Fin 3) :
    NewQHeisenbergAlgebra.hx (q := q) (ℏ := ℏ) (n := n) (l := l) (m := 0)
        (Ψ := Ψ) (piFn := 0) (Φ := Φ) α *
      NewQHeisenbergAlgebra.hy lam -
    NewQHeisenbergAlgebra.hy lam * NewQHeisenbergAlgebra.hx α = 0 := by
  have h := NewQHeisenbergAlgebra.rel_xy (q := q) (ℏ := ℏ) (n := n) (l := l) (m := 0)
    (Ψ := Ψ) (piFn := 0) (Φ := Φ) α lam β
  simpa using h

/-- Canonical `ℂ`-algebra homomorphism from the Remark 2.2 specialization
`NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0` onto `CanonicalHeisenbergAlgebra ℏ`, sending
$\hat{x}_\alpha \mapsto \hat{x}_\alpha$, $\hat{p}_\beta \mapsto \hat{p}_\beta$, and
$\hat{y}_\lambda \mapsto 0$. -/
noncomputable def newQHeisenbergToCanonical (ℏ : ℂ) :
    NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0 →ₐ[ℂ] CanonicalHeisenbergAlgebra ℏ :=
  NewQHeisenbergAlgebra.lift
    CanonicalHeisenbergAlgebra.x
    (fun _ => 0)
    CanonicalHeisenbergAlgebra.p
    (fun α _ β => by
      have h := CanonicalHeisenbergAlgebra.x_mul_p_sub_p_mul_x (ℏ := ℏ) α β
      simp only [zpow_one, one_smul, sub_self, zpow_zero, mul_one, canonicalPsi,
        AlgHom.commutes]
      rw [Algebra.smul_def, ← map_mul, h])
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)

/-- Single-mode canonical `ℂ`-algebra homomorphism from `WeylAlgebra ℂ Unit` into the Remark 2.2
specialization `NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0` when `ℏ ≠ 0`. -/
noncomputable def weylUnitToNewQHeisenberg {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    WeylAlgebra ℂ Unit →ₐ[ℂ] NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0 :=
  let X0 : NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0 :=
    NewQHeisenbergAlgebra.hx 0
  let D0 : NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0 :=
    (-I * ℏ)⁻¹ • NewQHeisenbergAlgebra.hp 0
  have hc : -I * ℏ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hℏ
  have hw : IsWeylPair (fun _ : Unit => X0) (fun _ : Unit => D0) := by
    rw [isWeylPair_iff]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl,
      fun {i j} hne => absurd (Subsingleton.elim i j) hne, fun _ => ?_⟩
    have hxp := classic_heisenberg_spec_xp_one ℏ 0 0 0
    have hpx : NewQHeisenbergAlgebra.hp (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
          (Ψ := fun _ _ _ => 1) (piFn := 0) (Φ := 0) 0 *
        NewQHeisenbergAlgebra.hx 0 -
        NewQHeisenbergAlgebra.hx 0 * NewQHeisenbergAlgebra.hp 0 =
        (-I * ℏ) • (1 : NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0) := by
      rw [← neg_sub, hxp, ← map_neg, Algebra.algebraMap_eq_smul_one]
      congr 1
      ring
    have hsc := congrArg (fun z => (-I * ℏ)⁻¹ • z) hpx
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at hsc
    exact sub_eq_iff_eq_add'.mp (by
      simpa only [D0, X0, smul_mul_assoc, mul_smul_comm] using hsc)
  WeylAlgebra.lift ℂ ⟨(fun _ => X0, fun _ => D0), hw⟩

/-- Polynomial multiplication operator $\hat{x}_n$ on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def polyMulX (n : Fin 3) : Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
  LinearMap.mulLeft ℂ (MvPolynomial.X n)

/-- Polynomial momentum operator $-i\hbar \partial_{x_m}$ on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def polyDerivP (ℏ : ℂ) (m : Fin 3) : Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
  (-I * ℏ) •
    ((MvPolynomial.pderiv (R := ℂ) (σ := Fin 3) m :
      Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)) :
      Module.End ℂ (MvPolynomial (Fin 3) ℂ))

/-- Full 3-mode Schrödinger polynomial representation `CanonicalHeisenbergAlgebra ℏ →ₐ[ℂ]
Module.End ℂ (MvPolynomial (Fin 3) ℂ)` for every `ℏ : ℂ`. -/
noncomputable def canonicalMvPolyRep (ℏ : ℂ) :
    CanonicalHeisenbergAlgebra ℏ →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
  CanonicalHeisenbergAlgebra.lift polyMulX (polyDerivP ℏ)
    (fun n m => by
      apply LinearMap.ext
      intro f
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, polyMulX, LinearMap.mulLeft_apply,
        polyDerivP, LinearMap.smul_apply, Module.algebraMap_end_apply]
      change MvPolynomial.X n * ((-I * ℏ) • MvPolynomial.pderiv m f) -
          (-I * ℏ) • MvPolynomial.pderiv m (MvPolynomial.X n * f) =
        (I * ℏ * if n = m then 1 else 0) • f
      by_cases hnm : n = m
      · subst hnm
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
        simp only [↓reduceIte, mul_one, MvPolynomial.smul_eq_C_mul, map_neg, map_mul]
        ring
      · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hnm, zero_mul, zero_add]
        simp only [hnm, ↓reduceIte, mul_zero, MvPolynomial.smul_eq_C_mul, map_zero, zero_mul]
        ring)
    (fun n m => by
      apply LinearMap.ext
      intro f
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, polyMulX, LinearMap.mulLeft_apply,
        LinearMap.zero_apply]
      ring)
    (fun n m => by
      apply LinearMap.ext
      intro f
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, polyDerivP, LinearMap.smul_apply,
        LinearMap.zero_apply]
      change (-I * ℏ) • MvPolynomial.pderiv n ((-I * ℏ) • MvPolynomial.pderiv m f) -
          (-I * ℏ) • MvPolynomial.pderiv m ((-I * ℏ) • MvPolynomial.pderiv n f) = 0
      rw [Derivation.map_smul, Derivation.map_smul, MvPolynomial.pderiv_comm n m f, sub_self])

/-- Nontriviality ($1 \neq 0$) of `CanonicalHeisenbergAlgebra ℏ` for every `ℏ : ℂ`. -/
theorem nontrivial_canonicalHeisenberg (ℏ : ℂ) :
    Nontrivial (CanonicalHeisenbergAlgebra ℏ) :=
  RingHom.domain_nontrivial (canonicalMvPolyRep ℏ).toRingHom

/-- Nontriviality ($1 \neq 0$) of the Remark 2.2 specialization
`NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0` for every `ℏ : ℂ`. -/
theorem nontrivial_newQHeisenberg_canonical (ℏ : ℂ) :
    Nontrivial (NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0) := by
  have : Nontrivial (CanonicalHeisenbergAlgebra ℏ) := nontrivial_canonicalHeisenberg ℏ
  exact RingHom.domain_nontrivial (newQHeisenbergToCanonical ℏ).toRingHom

/-- Nontriviality ($1 \neq 0$) of the literal Remark 2.2 ($\Psi = 1$) specialization
`NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0` for every `ℏ : ℂ`. -/
theorem nontrivial_newQHeisenberg_canonical_one (ℏ : ℂ) :
    Nontrivial (NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0) := by
  let φ : NewQHeisenbergAlgebra 1 ℏ 1 1 1 (fun _ _ _ => 1) 0 0 →ₐ[ℂ]
      Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
    NewQHeisenbergAlgebra.lift (fun _ => polyMulX 0) (fun _ => 0) (fun _ => polyDerivP ℏ 0)
      (fun _ _ _ => by
        simp only [zpow_one, one_smul, sub_self, zpow_zero, mul_one, map_one,
          ← Algebra.algebraMap_eq_smul_one]
        apply LinearMap.ext
        intro f
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, polyMulX, LinearMap.mulLeft_apply,
          polyDerivP, LinearMap.smul_apply, Module.algebraMap_end_apply]
        change MvPolynomial.X 0 * ((-I * ℏ) • MvPolynomial.pderiv 0 f) -
            (-I * ℏ) • MvPolynomial.pderiv 0 (MvPolynomial.X 0 * f) =
          (I * ℏ) • f
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
        simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul]
        ring)
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)
  exact RingHom.domain_nontrivial φ.toRingHom

/-- Explicit instantiation of `IsCanonicalHeisenbergRep` on the separable complete complex Hilbert
space `H := lp (fun _ : ℕ => ℂ) 2` for every `ℏ : ℂ`, establishing joint non-vacuity of
Definitions 1.1 and 1.2. -/
theorem exists_canonicalHeisenbergRep (ℏ : ℂ) :
    let H := lp (fun _ : ℕ => ℂ) 2
    CompleteSpace H ∧ TopologicalSpace.SeparableSpace H ∧
      ∃ X P : Fin 3 → Module.End ℂ H, IsCanonicalHeisenbergRep ℏ X P := by
  intro H
  have hsep : TopologicalSpace.SeparableSpace H := lp.separableSpace (by norm_num)
  refine ⟨inferInstance, hsep, ?_⟩
  let b := Module.Basis.ofVectorSpace ℂ H
  let ι := Module.Basis.ofVectorSpaceIndex ℂ H
  have hrank : ℵ₀ ≤ Module.rank ℂ H := by
    have hli := lp.linearIndependent_single_one (𝕜 := ℂ) (ι := ℕ) (p := 2)
    simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
  have hmk : ℵ₀ ≤ #ι := by
    rw [b.mk_eq_rank'']
    exact hrank
  have hinf : Infinite ι := Cardinal.infinite_iff.mpr hmk
  have hprod : #(ι × (Fin 3 → ℕ)) = #ι := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_left hmk
      (le_trans (le_of_eq (Cardinal.mk_eq_aleph0 (Fin 3 → ℕ))) hmk)
      (Cardinal.mk_ne_zero (Fin 3 → ℕ))
  obtain ⟨e⟩ := Cardinal.eq.mp hprod.symm
  let b' : Module.Basis (ι × (Fin 3 → ℕ)) ℂ H := b.reindex e
  let X : Fin 3 → Module.End ℂ H := fun n =>
    b'.constr ℂ fun ka => b' (ka.1, Function.update ka.2 n (ka.2 n + 1))
  let P : Fin 3 → Module.End ℂ H := fun m =>
    b'.constr ℂ fun ka =>
      if ka.2 m = 0 then 0
      else (-I * ℏ * (ka.2 m : ℂ)) • b' (ka.1, Function.update ka.2 m (ka.2 m - 1))
  refine ⟨X, P, ?_⟩
  rw [isCanonicalHeisenbergRep_iff]
  refine ⟨fun n m => ?_, fun n m => ?_, fun n m => ?_⟩
  · apply b'.ext
    rintro ⟨k, α⟩
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
      X, P, Module.Basis.constr_basis]
    by_cases hnm : n = m
    · subst hnm
      have hupd : Function.update (Function.update α n (α n + 1)) n (α n + 1 - 1) = α := by
        ext i
        by_cases hi : i = n
        · subst hi; simp
        · simp [hi]
      simp only [Function.update_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, hupd]
      by_cases h0 : α n = 0
      · simp [h0]
      · have hupd' : Function.update (Function.update α n (α n - 1)) n (α n - 1 + 1) = α := by
          ext i
          by_cases hi : i = n
          · subst hi; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
          · simp [hi]
        simp only [h0, ↓reduceIte, map_smul, Module.Basis.constr_basis,
          Function.update_self, hupd']
        rw [← sub_smul]
        congr 1
        ring
    · have hcomm :
          Function.update (Function.update α m (α m - 1)) n (α n + 1) =
            Function.update (Function.update α n (α n + 1)) m (α m - 1) := by
        ext i
        rcases eq_or_ne i n with rfl | hin
        · simp [hnm]
        · rcases eq_or_ne i m with rfl | him
          · simp [Ne.symm hnm]
          · simp [hin, him]
      simp only [hnm, ↓reduceIte, mul_zero, zero_smul, Function.update_of_ne (Ne.symm hnm)]
      by_cases hm : α m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte, map_smul, Module.Basis.constr_basis,
          Function.update_of_ne hnm]
        rw [hcomm, sub_self]
  · apply b'.ext
    rintro ⟨k, α⟩
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, X,
      Module.Basis.constr_basis]
    by_cases hnm : n = m
    · subst hnm; rw [sub_self]
    · have hcomm :
          Function.update (Function.update α m (α m + 1)) n
              (Function.update α m (α m + 1) n + 1) =
            Function.update (Function.update α n (α n + 1)) m
              (Function.update α n (α n + 1) m + 1) := by
        rw [Function.update_of_ne hnm, Function.update_of_ne (Ne.symm hnm)]
        ext i
        rcases eq_or_ne i n with rfl | hin
        · simp [hnm]
        · rcases eq_or_ne i m with rfl | him
          · simp [Ne.symm hnm]
          · simp [hin, him]
      rw [hcomm, sub_self]
  · apply b'.ext
    rintro ⟨k, α⟩
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, P,
      Module.Basis.constr_basis]
    by_cases hnm : n = m
    · subst hnm; rw [sub_self]
    · by_cases hm : α m = 0 <;> by_cases hn : α n = 0
      · simp [hm, hn]
      · simp [hm, hn, Function.update_of_ne (Ne.symm hnm)]
      · simp [hm, hn, Function.update_of_ne hnm]
      · simp only [hm, hn, ↓reduceIte, map_smul, Module.Basis.constr_basis,
          Function.update_of_ne hnm, Function.update_of_ne (Ne.symm hnm), smul_smul]
        have hcomm :
            Function.update (Function.update α m (α m - 1)) n (α n - 1) =
              Function.update (Function.update α n (α n - 1)) m (α m - 1) := by
          ext i
          rcases eq_or_ne i n with rfl | hin
          · simp [hnm]
          · rcases eq_or_ne i m with rfl | him
            · simp [Ne.symm hnm]
            · simp [hin, him]
        rw [hcomm, ← sub_smul]
        simp only [show (-I * ℏ * ↑(α m)) * (-I * ℏ * ↑(α n)) -
          (-I * ℏ * ↑(α n)) * (-I * ℏ * ↑(α m)) = 0 by ring, zero_smul]

end Remark2_2_Canonical

section Example2_4_Wess

/-- Dynamical function $\Psi_W(\alpha, \lambda, \beta) = \hbar^2 q^{3/2} \hat{y}_\lambda$
recovering Wess's $q$-deformed Heisenberg algebra (Example 2.4). -/
noncomputable def wessPsi (q qHalf ℏ : ℂ) :
    Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
  fun _ lam _ => (ℏ ^ 2 * q * qHalf) • freeNewY lam

/-- Example 2.4 (eq. (42), lines 668–706): for $n = -1$, $q^{1/2} \neq 0$, $(q^{1/2})^2 = q$,
$\hbar \neq 0$, and $\Psi_W = \hbar^2 q^{3/2} \hat{y}_0$, the generators $\hat{x}_0, \hat{p}_0,
\hat{y}_0$ satisfy Wess's commutation relation
$q^{1/2}\hat{x}_0\hat{p}_0 - q^{-1/2}\hat{p}_0\hat{x}_0 = i\hat{y}_0\hbar$ (eq. (4)). -/
theorem wess_spec_xp {q qHalf ℏ : ℂ} (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hℏ : ℏ ≠ 0)
    (l m : ℤ) (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    qHalf • (NewQHeisenbergAlgebra.hx (q := q) (ℏ := ℏ) (n := -1) (l := l) (m := m)
          (Ψ := wessPsi q qHalf ℏ) (piFn := piFn) (Φ := Φ) 0 *
        NewQHeisenbergAlgebra.hp 0) -
      qHalf⁻¹ • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hx 0) =
      (I * ℏ) • NewQHeisenbergAlgebra.hy 0 := by
  have h := NewQHeisenbergAlgebra.rel_xp_neg_one (q := q) (ℏ := ℏ) (l := l) (m := m)
    (Ψ := wessPsi q qHalf ℏ) (piFn := piFn) (Φ := Φ) 0 0 0
  simp only [wessPsi, map_smul, smul_smul] at h
  have hsc := congrArg (fun z => qHalf • z) h
  rw [smul_sub, smul_smul, smul_smul] at hsc
  have hq1 : qHalf * q⁻¹ = qHalf⁻¹ := by
    rw [← hq, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  rw [hq1] at hsc
  refine hsc.trans ?_
  congr 1
  rw [← hq]
  field_simp

/-- Example 2.4 (lines 688–695, Table 1 Row 4): for $m = -1$ and $\Pi = 0$,
$\hat{y}_0 \hat{x}_0 = q^{-1} \hat{x}_0 \hat{y}_0$ (eq. (5)). -/
theorem wess_spec_xy (q ℏ : ℂ) (n l : ℤ)
    (Ψ Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hy (q := q) (ℏ := ℏ) (n := n) (l := l) (m := -1)
        (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 *
      NewQHeisenbergAlgebra.hx 0 =
      q⁻¹ • (NewQHeisenbergAlgebra.hx 0 * NewQHeisenbergAlgebra.hy 0) :=
  NewQHeisenbergAlgebra.rel_xy_neg_one_zero 0 0 0 rfl

/-- Example 2.4 (lines 696–703): for $l = 0$ and $\Phi = 0$, $\hat{y}_0 \hat{p}_0 =
q \hat{p}_0 \hat{y}_0$ (eq. (6)). -/
theorem wess_spec_yp (q ℏ : ℂ) (n m : ℤ)
    (Ψ piFn : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hy (q := q) (ℏ := ℏ) (n := n) (l := 0) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := 0) 0 *
      NewQHeisenbergAlgebra.hp 0 =
      q • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0) :=
  NewQHeisenbergAlgebra.rel_yp_zero_zero 0 0 0 rfl

/-- Example 2.4 (line 669, Table 1 Row 5): for any $l \in \mathbb{Z}$ (including $l = -1$),
$q \neq 0$, and $\Phi = 0$, $\hat{y}_0 \hat{p}_0 = q \hat{p}_0 \hat{y}_0$ (eq. (6)). -/
theorem wess_spec_yp_any_l {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) (n l m : ℤ)
    (Ψ piFn : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hy (q := q) (ℏ := ℏ) (n := n) (l := l) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := 0) 0 *
      NewQHeisenbergAlgebra.hp 0 =
      q • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0) :=
  NewQHeisenbergAlgebra.rel_yp_zero_of_ne_zero hq 0 0 0 rfl

/-- Nonzeroness of $q$ from $q^{1/2} \neq 0$ and $(q^{1/2})^2 = q$. -/
theorem q_ne_zero_of_sq {q qHalf : ℂ} (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    q ≠ 0 := by
  intro h0
  apply hq0
  rw [sq] at hq
  exact (mul_eq_zero.mp (hq.trans h0)).elim id id

/-- Canonical `ℂ`-algebra homomorphism from the Wess specialization of `NewQHeisenbergAlgebra`
into `WessOreExtension` for any `qHalf ^ 2 = q`, `qHalf ≠ 0`, and `ℏ ≠ 0`. -/
noncomputable def newQHeisenbergToWessOre {q qHalf ℏ : ℂ}
    (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hℏ : ℏ ≠ 0) (l : ℤ) :
    NewQHeisenbergAlgebra q ℏ (-1) l (-1) (wessPsi q qHalf ℏ) 0 0 →ₐ[ℂ]
      WessOreExtension (q_ne_zero_of_sq hq hq0) qHalf ℏ := by
  have hq_ne : q ≠ 0 := q_ne_zero_of_sq hq hq0
  refine NewQHeisenbergAlgebra.lift
    (fun _ => WessOreExtension.x hq_ne qHalf ℏ)
    (fun _ => WessOreExtension.lam hq_ne qHalf ℏ)
    (fun _ => WessOreExtension.p hq_ne qHalf ℏ) ?_ ?_ ?_
  · intro _ _ _
    have h := congrArg (fun z => qHalf⁻¹ • z) (WessOreExtension.qHalf_xp_sub hq_ne hq hq0 (ℏ := ℏ))
    have hq1 : qHalf⁻¹ * qHalf⁻¹ = q⁻¹ := by rw [← hq, sq, mul_inv]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hq0, one_smul, smul_smul, hq1, smul_smul] at h
    rw [zpow_neg_one]
    refine h.trans ?_
    simp only [wessPsi, show (-1 : ℤ) - 1 = -(2 : ℤ) by norm_num, zpow_neg,
      map_smul, freeNewY_def, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, smul_smul]
    congr 1
    rw [← hq]
    field_simp
  · intro _ _ _
    simp only [zpow_neg_one, Pi.zero_apply, map_zero, smul_zero,
      WessOreExtension.lam_mul_x, sub_self]
  · intro _ _ _
    simp only [Pi.zero_apply, map_zero, smul_zero, WessOreExtension.lam_mul_p, smul_smul,
      ← zpow_add_one₀ hq_ne, sub_self]

/-- Canonical `ℂ`-algebra homomorphism from the Wess specialization of `NewQHeisenbergAlgebra`
into `WessAlgebra q qHalf ℏ` for `qHalf ^ 2 = q`, `qHalf ≠ 0`, `ℏ ≠ 0`. -/
noncomputable def newQHeisenbergToWess {q qHalf ℏ : ℂ}
    (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hℏ : ℏ ≠ 0) (l : ℤ) :
    NewQHeisenbergAlgebra q ℏ (-1) l (-1) (wessPsi q qHalf ℏ) 0 0 →ₐ[ℂ]
      WessAlgebra q qHalf ℏ := by
  have hq_ne : q ≠ 0 := q_ne_zero_of_sq hq hq0
  refine NewQHeisenbergAlgebra.lift
    (fun _ => WessAlgebra.x) (fun _ => WessAlgebra.lam) (fun _ => WessAlgebra.p) ?_ ?_ ?_
  · intro _ _ _
    have h := WessAlgebra.x_mul_p_sub_qInv_p_mul_x (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0
    rw [zpow_neg_one]
    refine h.trans ?_
    simp only [wessPsi, show (-1 : ℤ) - 1 = -(2 : ℤ) by norm_num, zpow_neg,
      map_smul, freeNewY_def, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, smul_smul]
    congr 1
    rw [← hq]
    field_simp
  · intro _ _ _
    simp only [zpow_neg_one, Pi.zero_apply, map_zero, smul_zero, WessAlgebra.lam_mul_x, sub_self]
  · intro _ _ _
    simp only [Pi.zero_apply, map_zero, smul_zero, WessAlgebra.lam_mul_p, smul_smul,
      ← zpow_add_one₀ hq_ne, sub_self]

/-- Nontriviality ($1 \neq 0$) of the Wess specialization of `NewQHeisenbergAlgebra` for all
`qHalf ^ 2 = q`, `qHalf ≠ 0`, `ℏ ≠ 0`, and `l : ℤ`, proved via `WessOreExtension`. -/
theorem nontrivial_newQHeisenberg_wess {q qHalf ℏ : ℂ}
    (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hℏ : ℏ ≠ 0) (l : ℤ) :
    Nontrivial (NewQHeisenbergAlgebra q ℏ (-1) l (-1) (wessPsi q qHalf ℏ) 0 0) :=
  RingHom.domain_nontrivial (newQHeisenbergToWessOre hq hq0 hℏ l).toRingHom

end Example2_4_Wess

section Example2_5_Schmudgen

/-- Example 2.5 (eqs. (45), (47)): for $l = 0$ and $\Phi = 0$, $\hat{u}\hat{p} = q\hat{p}\hat{u}$
(eq. (8)). -/
theorem schmudgen_spec_yp (q ℏ : ℂ) (n m : ℤ)
    (Ψ piFn : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hy (q := q) (ℏ := ℏ) (n := n) (l := 0) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := 0) 0 *
      NewQHeisenbergAlgebra.hp 0 =
      q • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0) :=
  NewQHeisenbergAlgebra.rel_yp_zero_zero 0 0 0 rfl

/-- Example 2.5 (Table 1 Row 6): for any $l \in \mathbb{Z}$, $q \neq 0$, and $\Phi = 0$,
$\hat{u}\hat{p} = q\hat{p}\hat{u}$ (eq. (8)). -/
theorem schmudgen_spec_yp_any_l {q : ℂ} (hq : q ≠ 0) (ℏ : ℂ) (n l m : ℤ)
    (Ψ piFn : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hy (q := q) (ℏ := ℏ) (n := n) (l := l) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := 0) 0 *
      NewQHeisenbergAlgebra.hp 0 =
      q • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0) :=
  NewQHeisenbergAlgebra.rel_yp_zero_of_ne_zero hq 0 0 0 rfl

/-- Example 2.5 (eq. (46), lines 723–730, Table 1 Row 7): for $m = -1$ and $\Pi = 0$,
$\hat{u}\hat{x} = q^{-1}\hat{x}\hat{u}$ (eq. (9)). -/
theorem schmudgen_spec_xy (q ℏ : ℂ) (n l : ℤ)
    (Ψ Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hy (q := q) (ℏ := ℏ) (n := n) (l := l) (m := -1)
        (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 *
      NewQHeisenbergAlgebra.hx 0 =
      q⁻¹ • (NewQHeisenbergAlgebra.hx 0 * NewQHeisenbergAlgebra.hy 0) :=
  NewQHeisenbergAlgebra.rel_xy_neg_one_zero 0 0 0 rfl

/-- Example 2.5 (eqs. (43), (48), Table 1 Row 9 corrected): for $n = 1$ and
$\Psi = (q^{-1/2} - q^{3/2}) \hat{u}^{-1}$ (represented by `freeNewY 1`), eq. (39) recovers
Schmüdgen's relation (12):
$\hat{x}\hat{p} - q\hat{p}\hat{x} = -i(q^{3/2} - q^{-1/2})\hat{u}^{-1}\hbar$. -/
theorem schmudgen_spec_xp_pos (q qHalf ℏ : ℂ) (l m : ℤ)
    (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun _ _ _ => (qHalf⁻¹ - q * qHalf) • freeNewY 1
    NewQHeisenbergAlgebra.hx (q := q) (ℏ := ℏ) (n := 1) (l := l) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := Φ) 0 *
      NewQHeisenbergAlgebra.hp 0 -
    q • (NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hx 0) =
      (-I * (q * qHalf - qHalf⁻¹) * ℏ) • NewQHeisenbergAlgebra.hy 1 := by
  intro Ψ
  have h := NewQHeisenbergAlgebra.rel_xp_one (q := q) (ℏ := ℏ) (l := l) (m := m)
    (Ψ := Ψ) (piFn := piFn) (Φ := Φ) 0 0 0
  simp only [Ψ, map_smul, smul_smul] at h
  refine h.trans ?_
  congr 1
  ring

/-- Example 2.5 (eq. (44), lines 740–749, Table 1 Row 8): for $n = -1$, $(q^{1/2})^2 = q$,
$q^{1/2} \neq 0$, $\hbar \neq 0$, and $\Psi = (q^{1/2} - q^{5/2})\hbar^2 \hat{u}$, eq. (39)
recovers Schmüdgen's relation (11):
$\hat{p}\hat{x} - q\hat{x}\hat{p} = i(q^{3/2} - q^{-1/2})\hat{u}\hbar$. -/
theorem schmudgen_spec_xp_neg {q qHalf ℏ : ℂ} (hq2 : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0)
    (hℏ : ℏ ≠ 0) (l m : ℤ)
    (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun _ lam _ => ((qHalf - q ^ 2 * qHalf) * ℏ ^ 2) • freeNewY lam
    NewQHeisenbergAlgebra.hp (q := q) (ℏ := ℏ) (n := -1) (l := l) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := Φ) 0 *
      NewQHeisenbergAlgebra.hx 0 -
    q • (NewQHeisenbergAlgebra.hx 0 * NewQHeisenbergAlgebra.hp 0) =
      (I * (q * qHalf - qHalf⁻¹) * ℏ) • NewQHeisenbergAlgebra.hy 0 := by
  intro Ψ
  have hq : q ≠ 0 := q_ne_zero_of_sq hq2 hq0
  have h := NewQHeisenbergAlgebra.rel_px_neg_one (q := q) (ℏ := ℏ) (l := l) (m := m)
    (Ψ := Ψ) (piFn := piFn) (Φ := Φ) hq 0 0 0
  simp only [Ψ, map_smul, smul_smul] at h
  refine h.trans ?_
  congr 1
  rw [← hq2]
  field_simp
  ring

/-- Canonical `ℂ`-algebra homomorphism from the Schmüdgen $n = -1$ specialization of
`NewQHeisenbergAlgebra` into `SchmudgenAlgebra q qHalf ℏ`. -/
noncomputable def newQHeisenbergSchmudgenNegToSchmudgen {q qHalf ℏ : ℂ}
    (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hℏ : ℏ ≠ 0) (l : ℤ) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun _ lam _ => ((qHalf - q ^ 2 * qHalf) * ℏ ^ 2) • freeNewY lam
    NewQHeisenbergAlgebra q ℏ (-1) l (-1) Ψ 0 0 →ₐ[ℂ] SchmudgenAlgebra q qHalf ℏ := by
  have hq_ne : q ≠ 0 := q_ne_zero_of_sq hq hq0
  refine NewQHeisenbergAlgebra.lift
    (fun _ => SchmudgenAlgebra.x) (fun _ => SchmudgenAlgebra.u) (fun _ => SchmudgenAlgebra.p)
    ?_ ?_ ?_
  · intro _ _ _
    have h := congrArg (fun z => (-q⁻¹) • z) (SchmudgenAlgebra.p_mul_x_sub (q := q)
      (qHalf := qHalf) (ℏ := ℏ))
    rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hq_ne, neg_one_smul, neg_smul,
      sub_neg_eq_add, add_comm, ← sub_eq_add_neg, smul_smul] at h
    rw [zpow_neg_one]
    refine h.trans ?_
    simp only [show (-1 : ℤ) - 1 = -(2 : ℤ) by norm_num, zpow_neg, map_smul,
      freeNewY_def, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, smul_smul]
    congr 1
    rw [← hq]
    field_simp
    ring
  · intro _ _ _
    simp only [zpow_neg_one, Pi.zero_apply, map_zero, smul_zero, SchmudgenAlgebra.u_mul_x,
      sub_self]
  · intro _ _ _
    simp only [Pi.zero_apply, map_zero, smul_zero, SchmudgenAlgebra.u_mul_p, smul_smul,
      ← zpow_add_one₀ hq_ne, sub_self]

/-- Nontriviality ($1 \neq 0$) of the Schmüdgen $n = -1$ specialization of `NewQHeisenbergAlgebra`
for all `qHalf ^ 2 = q`, `qHalf ≠ 0`, `ℏ ≠ 0`, and `l : ℤ`. -/
theorem nontrivial_newQHeisenberg_schmudgen {q qHalf ℏ : ℂ}
    (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hℏ : ℏ ≠ 0) (l : ℤ) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun _ lam _ => ((qHalf - q ^ 2 * qHalf) * ℏ ^ 2) • freeNewY lam
    Nontrivial (NewQHeisenbergAlgebra q ℏ (-1) l (-1) Ψ 0 0) := by
  have : Nontrivial (SchmudgenAlgebra q qHalf ℏ) := SchmudgenAlgebra.nontrivial hq hq0
  exact RingHom.domain_nontrivial
    (newQHeisenbergSchmudgenNegToSchmudgen hq hq0 hℏ l).toRingHom

/-- Nontriviality ($1 \neq 0$) of the Schmüdgen $n = 1$ specialization of `NewQHeisenbergAlgebra`
for all `q ≠ 0`, `qHalf, ℏ : ℂ`, and `l : ℤ`, proved via shift operators on `ℤ → ℂ`. -/
theorem nontrivial_newQHeisenberg_schmudgen_pos {q : ℂ} (hq : q ≠ 0) (qHalf ℏ : ℂ) (l : ℤ) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun _ _ _ => (qHalf⁻¹ - q * qHalf) • freeNewY 1
    Nontrivial (NewQHeisenbergAlgebra q ℏ 1 l (-1) Ψ 0 0) := by
  intro Ψ
  let d : ℂ := (-I * (q * qHalf - qHalf⁻¹) * ℏ)
  let Y : Module.End ℂ (ℤ → ℂ) :=
    { toFun := fun f k => q ^ k * f k
      map_add' := fun u v => by ext k; simp [mul_add]
      map_smul' := fun c v => by ext k; simp; ring }
  let X : Module.End ℂ (ℤ → ℂ) :=
    { toFun := fun f k => f (k + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : Module.End ℂ (ℤ → ℂ) :=
    { toFun := fun f k => d * (k : ℂ) * q ^ (k - 1) * f (k - 1)
      map_add' := fun u v => by ext k; simp [mul_add]
      map_smul' := fun c v => by ext k; simp; ring }
  let φ : NewQHeisenbergAlgebra q ℏ 1 l (-1) Ψ 0 0 →ₐ[ℂ] Module.End ℂ (ℤ → ℂ) :=
    NewQHeisenbergAlgebra.lift (fun _ => X) (fun _ => Y) (fun _ => P)
      (fun _ _ _ => by
        ext f k
        simp only [Ψ, map_smul, freeNewY_def, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
          LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, X, P, Y, LinearMap.coe_mk, AddHom.coe_mk, zpow_one,
          sub_self, zpow_zero, add_sub_cancel_right, sub_add_cancel, Int.cast_add, Int.cast_one]
        have hk : q * (d * (k : ℂ) * q ^ (k - 1)) = d * (k : ℂ) * q ^ k := by
          calc
            q * (d * (k : ℂ) * q ^ (k - 1)) = d * (k : ℂ) * (q * q ^ (k - 1)) := by ring
            _ = d * (k : ℂ) * q ^ k := by rw [← zpow_one_add₀ hq, add_sub_cancel]
        calc
          d * ((k : ℂ) + 1) * q ^ k * f k - q * (d * (k : ℂ) * q ^ (k - 1) * f k)
            = d * ((k : ℂ) + 1) * q ^ k * f k - d * (k : ℂ) * q ^ k * f k := by
                rw [← mul_assoc q, hk]
          _ = I * 1 * ℏ * ((qHalf⁻¹ - q * qHalf) * (q ^ k * f k)) := by
                dsimp only [d]; ring)
      (fun _ _ _ => by
        ext f k
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          mul_apply_eq_comp, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, X, Y,
          LinearMap.coe_mk, AddHom.coe_mk, zpow_neg_one, map_zero, smul_zero, zpow_add_one₀ hq]
        have hqinv : q⁻¹ * (q ^ k * q) = q ^ k := by
          rw [mul_comm (q ^ k) q, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
        calc
          q⁻¹ * (q ^ k * q * f (k + 1)) - q ^ k * f (k + 1)
            = (q⁻¹ * (q ^ k * q) - q ^ k) * f (k + 1) := by ring
          _ = 0 := by rw [hqinv, sub_self, zero_mul])
      (fun _ _ _ => by
        ext f k
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
          mul_apply_eq_comp, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Y, P,
          LinearMap.coe_mk, AddHom.coe_mk, map_zero, smul_zero]
        have h1 : q ^ (l + 1) = q ^ l * q := zpow_add_one₀ hq l
        have h2 : q ^ k = q * q ^ (k - 1) := by rw [← zpow_one_add₀ hq, add_sub_cancel]
        rw [h1, h2]
        ring)
  exact RingHom.domain_nontrivial φ.toRingHom

end Example2_5_Schmudgen

section Example2_6_WessSchwenk

/-- Dynamical function $\Psi_{WS} = q\hbar^2$ for Wess–Schwenk specialization (Example 2.6). -/
noncomputable def wessSchwenkPsi (q ℏ : ℂ) :
    Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
  fun _ _ _ => algebraMap ℂ _ (q * ℏ ^ 2)

/-- Dynamical function $\Phi_{WS} = q^{-1}\hbar^2$ for Wess–Schwenk specialization
(Example 2.6). -/
noncomputable def wessSchwenkPhi (q ℏ : ℂ) :
    Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
  fun _ _ _ => algebraMap ℂ _ (q⁻¹ * ℏ ^ 2)

/-- Example 2.6 (eqs. (49), (52)–(54), Table 1 Row 10): for $n = -1$, $q \neq 0$, $\hbar \neq 0$,
and $\Psi_{WS} = q\hbar^2$, eq. (39) recovers Wess–Schwenk's relation
$\hat{p}\hat{x} - q\hat{x}\hat{p} = -i\hbar$ (eq. (18)). -/
theorem wessSchwenk_spec_px {q ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0) (l m : ℤ)
    (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hp (q := q) (ℏ := ℏ) (n := -1) (l := l) (m := m)
        (Ψ := wessSchwenkPsi q ℏ) (piFn := piFn) (Φ := Φ) 0 *
      NewQHeisenbergAlgebra.hx 0 -
    q • (NewQHeisenbergAlgebra.hx 0 * NewQHeisenbergAlgebra.hp 0) =
      algebraMap ℂ _ (-I * ℏ) := by
  have h := NewQHeisenbergAlgebra.rel_px_neg_one (q := q) (ℏ := ℏ) (l := l) (m := m)
    (Ψ := wessSchwenkPsi q ℏ) (piFn := piFn) (Φ := Φ) hq 0 0 0
  rw [wessSchwenkPsi, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_smul,
    ← Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  congr 1
  field_simp

/-- Example 2.6 (eq. (50), lines 775–785, Table 1 Row 11): for $l = -1$, $\hbar \neq 0$, and
$\Phi_{WS} = q^{-1}\hbar^2$, eq. (41) recovers Wess–Schwenk's relation
$\hat{p}\overline{\hat{x}} - q^{-1}\overline{\hat{x}}\hat{p} = -i q^{-1}\hbar$ (eq. (19)). -/
theorem wessSchwenk_spec_py {q ℏ : ℂ} (hℏ : ℏ ≠ 0) (n m : ℤ)
    (Ψ piFn : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hp (q := q) (ℏ := ℏ) (n := n) (l := -1) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := wessSchwenkPhi q ℏ) 0 *
      NewQHeisenbergAlgebra.hy 0 -
    q⁻¹ • (NewQHeisenbergAlgebra.hy 0 * NewQHeisenbergAlgebra.hp 0) =
      algebraMap ℂ _ (-I * q⁻¹ * ℏ) := by
  have h := NewQHeisenbergAlgebra.rel_py_neg_one (q := q) (ℏ := ℏ) (n := n) (m := m)
    (Ψ := Ψ) (piFn := piFn) (Φ := wessSchwenkPhi q ℏ) 0 0 0
  rw [wessSchwenkPhi, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_smul,
    ← Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  congr 1
  field_simp

/-- Example 2.6 (eq. (51), lines 785–795, Table 1 Row 12): for $m = -1$, $q \neq 0$, and
$\Pi = 0$, eq. (40) recovers $\hat{x}\overline{\hat{x}} = q\overline{\hat{x}}\hat{x}$
(eq. (20)). -/
theorem wessSchwenk_spec_xy {q ℏ : ℂ} (hq : q ≠ 0) (n l : ℤ)
    (Ψ Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    NewQHeisenbergAlgebra.hx (q := q) (ℏ := ℏ) (n := n) (l := l) (m := -1)
        (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 *
      NewQHeisenbergAlgebra.hy 0 =
      q • (NewQHeisenbergAlgebra.hy 0 * NewQHeisenbergAlgebra.hx 0) := by
  have h := NewQHeisenbergAlgebra.rel_xy_neg_one_zero (q := q) (ℏ := ℏ) (n := n) (l := l)
    (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 0 0 rfl
  have hsc := congrArg (fun z => q • z) h
  simpa [smul_smul, mul_inv_cancel₀ hq] using hsc.symm

/-- Canonical `ℂ`-algebra homomorphism from Wess–Schwenk's algebra `WessSchwenkAlgebra q ℏ`
into the $(n = -1, l = -1, m = -1)$ specialization of `NewQHeisenbergAlgebra` (Example 2.6). -/
noncomputable def wessSchwenkToNewQHeisenberg {q ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0) :
    WessSchwenkAlgebra q ℏ →ₐ[ℂ]
      NewQHeisenbergAlgebra q ℏ (-1) (-1) (-1) (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ) :=
  WessSchwenkAlgebra.lift
    (NewQHeisenbergAlgebra.hx 0)
    (NewQHeisenbergAlgebra.hp 0)
    (NewQHeisenbergAlgebra.hy 0)
    (wessSchwenk_spec_px hq hℏ (-1) (-1) 0 (wessSchwenkPhi q ℏ))
    (wessSchwenk_spec_py hℏ (-1) (-1) (wessSchwenkPsi q ℏ) 0)
    (wessSchwenk_spec_xy hq (-1) (-1) (wessSchwenkPsi q ℏ) (wessSchwenkPhi q ℏ))

/-- Canonical quotient `ℂ`-algebra homomorphism from the Wess–Schwenk specialization of
`NewQHeisenbergAlgebra` onto `WessSchwenkAlgebra q ℏ` when `q ≠ 0` and `ℏ ≠ 0`. -/
noncomputable def newQHeisenbergToWessSchwenk {q ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0) :
    NewQHeisenbergAlgebra q ℏ (-1) (-1) (-1) (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ) →ₐ[ℂ]
      WessSchwenkAlgebra q ℏ :=
  NewQHeisenbergAlgebra.lift
    (fun _ => WessSchwenkAlgebra.x)
    (fun _ => WessSchwenkAlgebra.xBar)
    (fun _ => WessSchwenkAlgebra.p)
    (fun _ _ _ => by
      have h := congrArg (fun z => (-q⁻¹) • z) (WessSchwenkAlgebra.p_mul_x_sub (q := q) (ℏ := ℏ))
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hq, neg_one_smul, neg_smul,
        sub_neg_eq_add, add_comm, ← sub_eq_add_neg, Algebra.algebraMap_eq_smul_one, smul_smul] at h
      rw [zpow_neg_one]
      refine h.trans ?_
      simp only [wessSchwenkPsi, show (-1 : ℤ) - 1 = -(2 : ℤ) by norm_num, zpow_neg,
        AlgHom.commutes]
      rw [Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      field_simp)
    (fun _ _ _ => by
      have h := congrArg (fun z => q⁻¹ • z) (WessSchwenkAlgebra.x_mul_xBar (q := q) (ℏ := ℏ))
      rw [smul_smul, inv_mul_cancel₀ hq, one_smul] at h
      simp only [zpow_neg_one, Pi.zero_apply, map_zero, smul_zero, ← h, sub_self])
    (fun _ _ _ => by
      have h := congrArg Neg.neg (WessSchwenkAlgebra.p_mul_xBar_sub (q := q) (ℏ := ℏ))
      rw [neg_sub, ← map_neg] at h
      rw [zpow_neg_one, neg_add_cancel, zpow_zero, one_smul]
      refine h.trans ?_
      simp only [wessSchwenkPhi, zpow_neg_one, AlgHom.commutes]
      rw [Algebra.smul_def, ← map_mul]
      congr 1
      field_simp)

/-- Nontriviality ($1 \neq 0$) of the Wess–Schwenk specialization of `NewQHeisenbergAlgebra`
for every $q \neq 0$ and $\hbar \neq 0$, deduced via `newQHeisenbergToWessSchwenk` and
`WessSchwenkOreExtension.nontrivial_wessSchwenkAlgebra`. -/
theorem nontrivial_newQHeisenberg_wessSchwenk {q ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0) :
    Nontrivial
      (NewQHeisenbergAlgebra q ℏ (-1) (-1) (-1) (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ)) := by
  have : Nontrivial (WessSchwenkAlgebra q ℏ) :=
    WessSchwenkOreExtension.nontrivial_wessSchwenkAlgebra hq
  exact RingHom.domain_nontrivial (newQHeisenbergToWessSchwenk (q := q) (ℏ := ℏ) hq hℏ).toRingHom

/-- Nontriviality ($1 \neq 0$) of the real-exponent Wess–Schwenk specialization
`NewQHeisenbergRealAlgebra q ℏ (-1) (-1) (-1)` for real $q \neq 0, \hbar \neq 0$. -/
theorem nontrivial_newQHeisenbergReal_wessSchwenk {q ℏ : ℝ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0) :
    Nontrivial (NewQHeisenbergRealAlgebra q ℏ (-1) (-1) (-1)
      (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ)) := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have : Nontrivial (NewQHeisenbergAlgebra (q : ℂ) (ℏ : ℂ) (-1) (-1) (-1)
      (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ)) :=
    nontrivial_newQHeisenberg_wessSchwenk hqc hℏc
  simpa only [Int.cast_neg, Int.cast_one] using
    (NewQHeisenbergRealAlgebra.equivInt q ℏ (-1) (-1) (-1)
      (wessSchwenkPsi q ℏ) 0 (wessSchwenkPhi q ℏ)).toEquiv.nontrivial

end Example2_6_WessSchwenk

section Example2_7_ArefevaVolovich

/-- Example 2.7 (eqs. (55), (57)–(61), Table 1 Row 13): for $n = -1$, $q \neq 0$, $\hbar \neq 0$,
and $\Psi = \hbar^2 q^{3/2}$, eq. (39) recovers Aref'eva–Volovich's relation
$\hat{p}_k \hat{x}_j - q \hat{x}_j \hat{p}_k = -i\hbar q^{1/2}$ (eq. (37)). -/
theorem arefevaVolovich_spec_hbar {q qHalf ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0) (l m : ℤ)
    (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) (j k : Fin 3) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun _ _ _ => algebraMap ℂ _ (ℏ ^ 2 * q * qHalf)
    NewQHeisenbergAlgebra.hp (q := q) (ℏ := ℏ) (n := -1) (l := l) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := Φ) k *
      NewQHeisenbergAlgebra.hx j -
    q • (NewQHeisenbergAlgebra.hx j * NewQHeisenbergAlgebra.hp k) =
      algebraMap ℂ _ (-I * ℏ * qHalf) := by
  intro Ψ
  have h := NewQHeisenbergAlgebra.rel_px_neg_one (q := q) (ℏ := ℏ) (l := l) (m := m)
    (Ψ := Ψ) (piFn := piFn) (Φ := Φ) hq j 0 k
  rw [show Ψ j 0 k = algebraMap ℂ _ (ℏ ^ 2 * q * qHalf) from rfl, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_smul, ← Algebra.algebraMap_eq_smul_one] at h
  refine h.trans ?_
  congr 1
  field_simp

/-- Canonical `ℂ`-algebra homomorphism from `ArefevaVolovichAlgebra (Fin 3) q qHalf ℏ` into the
$n = -1$ specialization of `NewQHeisenbergAlgebra` (Example 2.7, eq. (55)). -/
noncomputable def arefevaVolovichToNewQHeisenberg {q qHalf ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0)
    (l m : ℤ) (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    ArefevaVolovichAlgebra (Fin 3) q qHalf ℏ →ₐ[ℂ]
      NewQHeisenbergAlgebra q ℏ (-1) l m
        (fun _ _ _ => algebraMap ℂ _ (ℏ ^ 2 * q * qHalf)) piFn Φ :=
  ArefevaVolovichAlgebra.lift NewQHeisenbergAlgebra.hx NewQHeisenbergAlgebra.hp
    (fun j k => arefevaVolovich_spec_hbar (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hℏ l m piFn Φ j k)

/-- Canonical quotient `ℂ`-algebra homomorphism from the Aref'eva–Volovich $q$-$\hbar$
specialization of `NewQHeisenbergAlgebra` (`piFn = 0, Φ = 0`) onto
`ArefevaVolovichAlgebra (Fin 3) q qHalf ℏ` (Table 1 Row 13). -/
noncomputable def newQHeisenbergToArefevaVolovich {q qHalf ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0)
    (l m : ℤ) :
    NewQHeisenbergAlgebra q ℏ (-1) l m
        (fun _ _ _ => algebraMap ℂ _ (ℏ ^ 2 * q * qHalf)) 0 0 →ₐ[ℂ]
      ArefevaVolovichAlgebra (Fin 3) q qHalf ℏ :=
  NewQHeisenbergAlgebra.lift
    ArefevaVolovichAlgebra.x
    (fun _ => 0)
    ArefevaVolovichAlgebra.p
    (fun j _ k => by
      have h := congrArg (fun z => (-q⁻¹) • z)
        (ArefevaVolovichAlgebra.p_mul_x_sub (ι := Fin 3) (q := q) (qHalf := qHalf) (ℏ := ℏ) j k)
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hq, neg_one_smul, neg_smul,
        sub_neg_eq_add, add_comm, ← sub_eq_add_neg, Algebra.algebraMap_eq_smul_one, smul_smul] at h
      rw [zpow_neg_one]
      refine h.trans ?_
      simp only [show (-1 : ℤ) - 1 = -(2 : ℤ) by norm_num, zpow_neg, AlgHom.commutes]
      rw [Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1
      field_simp)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)

/-- Nontriviality ($1 \neq 0$) of the Aref'eva–Volovich $q$-$\hbar$ specialization of
`NewQHeisenbergAlgebra` (`piFn = 0, Φ = 0`, Table 1 Row 13) for all `q ≠ 0`, `ℏ ≠ 0`,
`qHalf : ℂ`, and `l m : ℤ`. -/
theorem nontrivial_newQHeisenberg_arefevaVolovich {q qHalf ℏ : ℂ} (hq : q ≠ 0) (hℏ : ℏ ≠ 0)
    (l m : ℤ) :
    Nontrivial (NewQHeisenbergAlgebra q ℏ (-1) l m
      (fun _ _ _ => algebraMap ℂ _ (ℏ ^ 2 * q * qHalf)) 0 0) := by
  have : Nontrivial (ArefevaVolovichAlgebra (Fin 3) q qHalf ℏ) :=
    ArefevaVolovichAlgebra.nontrivial (Fin 3) q qHalf ℏ
  exact RingHom.domain_nontrivial
    (newQHeisenbergToArefevaVolovich (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hℏ l m).toRingHom

/-- Example 2.7 (eq. (56)): for $n = 1$ and $\Psi(\alpha, \lambda, \beta) = D_{\alpha\beta}(q)$,
eq. (39) recovers Aref'eva–Volovich's quantization relation
$\hat{x}_j \hat{p}_k - q \hat{p}_k \hat{x}_j = i\hbar D_{jk}(q)$ (eq. (38)). -/
theorem arefevaVolovich_spec_quant (q ℏ : ℂ) (D : Fin 3 → Fin 3 → ℂ) (l m : ℤ)
    (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) (j k : Fin 3) :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen :=
      fun α _ β => algebraMap ℂ _ (D α β)
    NewQHeisenbergAlgebra.hx (q := q) (ℏ := ℏ) (n := 1) (l := l) (m := m)
        (Ψ := Ψ) (piFn := piFn) (Φ := Φ) j *
      NewQHeisenbergAlgebra.hp k -
    q • (NewQHeisenbergAlgebra.hp k * NewQHeisenbergAlgebra.hx j) =
      algebraMap ℂ _ (I * ℏ * D j k) := by
  intro Ψ
  have h := NewQHeisenbergAlgebra.rel_xp_one (q := q) (ℏ := ℏ) (l := l) (m := m)
    (Ψ := Ψ) (piFn := piFn) (Φ := Φ) j 0 k
  rw [show Ψ j 0 k = algebraMap ℂ _ (D j k) from rfl, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_smul, ← Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- Canonical `ℂ`-algebra homomorphism from `ArefevaVolovichQuantAlgebra (Fin 3) q ℏ D` into the
$n = 1$ specialization of `NewQHeisenbergAlgebra` (Example 2.7, eq. (56)). -/
noncomputable def arefevaVolovichQuantToNewQHeisenberg (q ℏ : ℂ) (D : Fin 3 → Fin 3 → ℂ)
    (l m : ℤ) (piFn Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen) :
    ArefevaVolovichQuantAlgebra (Fin 3) q ℏ D →ₐ[ℂ]
      NewQHeisenbergAlgebra q ℏ 1 l m
        (fun α _ β => algebraMap ℂ _ (D α β)) piFn Φ :=
  ArefevaVolovichQuantAlgebra.lift NewQHeisenbergAlgebra.hx NewQHeisenbergAlgebra.hp
    (fun j k => arefevaVolovich_spec_quant q ℏ D l m piFn Φ j k)

/-- Canonical quotient `ℂ`-algebra homomorphism from the Aref'eva–Volovich quantization
specialization of `NewQHeisenbergAlgebra` (`piFn = 0, Φ = 0`) onto
`ArefevaVolovichQuantAlgebra (Fin 3) q ℏ D` (Example 2.7, eq. (56)). -/
noncomputable def newQHeisenbergToArefevaVolovichQuant (q ℏ : ℂ) (D : Fin 3 → Fin 3 → ℂ)
    (l m : ℤ) :
    NewQHeisenbergAlgebra q ℏ 1 l m
        (fun α _ β => algebraMap ℂ _ (D α β)) 0 0 →ₐ[ℂ]
      ArefevaVolovichQuantAlgebra (Fin 3) q ℏ D :=
  NewQHeisenbergAlgebra.lift
    ArefevaVolovichQuantAlgebra.x
    (fun _ => 0)
    ArefevaVolovichQuantAlgebra.p
    (fun j _ k => by
      have h := ArefevaVolovichQuantAlgebra.x_mul_p_sub (ι := Fin 3) (q := q) (ℏ := ℏ) (D := D) j k
      simp only [zpow_one, sub_self, zpow_zero, mul_one, AlgHom.commutes]
      have hr : (I * ℏ) • algebraMap ℂ (ArefevaVolovichQuantAlgebra (Fin 3) q ℏ D) (D j k) =
          algebraMap ℂ _ (I * ℏ * D j k) := by
        rw [Algebra.smul_def, ← map_mul]
      exact h.trans hr.symm)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)

/-- Nontriviality ($1 \neq 0$) of the Aref'eva–Volovich quantization specialization of
`NewQHeisenbergAlgebra` (`piFn = 0, Φ = 0`) for all `q, ℏ : ℂ`, `D`, and `l m : ℤ`. -/
theorem nontrivial_newQHeisenberg_arefevaVolovichQuant (q ℏ : ℂ) (D : Fin 3 → Fin 3 → ℂ)
    (l m : ℤ) :
    Nontrivial (NewQHeisenbergAlgebra q ℏ 1 l m
      (fun α _ β => algebraMap ℂ _ (D α β)) 0 0) := by
  have : Nontrivial (ArefevaVolovichQuantAlgebra (Fin 3) q ℏ D) :=
    ArefevaVolovichQuantAlgebra.nontrivial (Fin 3) q ℏ D
  exact RingHom.domain_nontrivial
    (newQHeisenbergToArefevaVolovichQuant q ℏ D l m).toRingHom

end Example2_7_ArefevaVolovich

section ErrataCounterexamples

private noncomputable def freeListCons (j : Fin 3) : Module.End ℂ (List (Fin 3) →₀ ℂ) :=
  Finsupp.lsum ℂ fun w : List (Fin 3) =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (Finsupp.single (j :: w) (1 : ℂ))

private noncomputable def freeListDerivWord (ℏ : ℂ) (k : Fin 3) :
    List (Fin 3) → (List (Fin 3) →₀ ℂ)
  | [] => 0
  | j :: ws =>
    freeListCons j (freeListDerivWord ℏ k ws) +
      (-I * ℏ * if j = k then 1 else 0) • Finsupp.single ws 1

private noncomputable def freeListDeriv (ℏ : ℂ) (k : Fin 3) :
    Module.End ℂ (List (Fin 3) →₀ ℂ) :=
  Finsupp.lsum ℂ fun w : List (Fin 3) =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (freeListDerivWord ℏ k w)

/-- Counterexample for Remark 2.2 (line 652): in the 3-mode algebra
`NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0`, the position generators $\hat{x}_0$ and
$\hat{x}_1$ do not commute ($\hat{x}_0 \hat{x}_1 \neq \hat{x}_1 \hat{x}_0$), because eqs.
(39)–(41) impose no commutativity between distinct position modes. -/
theorem counterexample_newQHeisenberg_canonical_not_comm (ℏ : ℂ) :
    NewQHeisenbergAlgebra.hx (q := 1) (ℏ := ℏ) (n := 1) (l := 1) (m := 1)
        (Ψ := canonicalPsi) (piFn := 0) (Φ := 0) 0 *
      NewQHeisenbergAlgebra.hx 1 ≠
    NewQHeisenbergAlgebra.hx 1 * NewQHeisenbergAlgebra.hx 0 := by
  let φ : NewQHeisenbergAlgebra 1 ℏ 1 1 1 canonicalPsi 0 0 →ₐ[ℂ]
      Module.End ℂ (List (Fin 3) →₀ ℂ) :=
    NewQHeisenbergAlgebra.lift freeListCons (fun _ => 0) (freeListDeriv ℏ)
      (fun α _ β => by
        apply Finsupp.lhom_ext'
        intro w
        apply LinearMap.ext_ring
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, mul_apply_eq_comp, freeListDeriv, Finsupp.lsum_single,
          LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, freeListCons,
          freeListDerivWord, zpow_one, sub_self, zpow_zero, canonicalPsi,
          AlgHom.commutes, Module.algebraMap_end_apply]
        abel_nf
        simp [smul_eq_mul])
      (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)
  intro heq
  have hact := congrArg (fun a => (φ a (Finsupp.single [] 1)) [0, 1]) heq
  have hx0 : φ (NewQHeisenbergAlgebra.hx 0) = freeListCons 0 := by simp [φ]
  have hx1 : φ (NewQHeisenbergAlgebra.hx 1) = freeListCons 1 := by simp [φ]
  simp only [map_mul, hx0, hx1, mul_apply_eq_comp, freeListCons, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, Finsupp.single_apply] at hact
  simp at hact

/-- Counterexample for Example 2.6 (line 761): in the nontrivial algebra `WessSchwenkAlgebra 2 1`
($q = 2 \neq 0, \hbar = 1$), setting $l = 0$ with $\Phi = q^{-1}\hbar^2$ in eq. (41) requires
$\overline{\hat{x}}\hat{p} - 2\hat{p}\overline{\hat{x}} = i \cdot 2^{-1}$, which fails in
`WessSchwenkAlgebra 2 1`. -/
theorem counterexample_example2_6_l_eq_zero :
    WessSchwenkAlgebra.xBar (q := 2) (ℏ := 1) * WessSchwenkAlgebra.p -
      (2 : ℂ) • (WessSchwenkAlgebra.p * WessSchwenkAlgebra.xBar) ≠
      algebraMap ℂ _ (I * (2 : ℂ)⁻¹) := by
  have : Nontrivial (WessSchwenkAlgebra 2 1) :=
    WessSchwenkOreExtension.nontrivial_wessSchwenkAlgebra (by norm_num)
  have hrel := WessSchwenkAlgebra.p_mul_xBar_sub (q := 2) (ℏ := 1)
  have hsc := congrArg (fun z => (-2 : ℂ) • z) hrel
  have heq : WessSchwenkAlgebra.xBar (q := 2) (ℏ := 1) * WessSchwenkAlgebra.p -
      (2 : ℂ) • (WessSchwenkAlgebra.p * WessSchwenkAlgebra.xBar) =
      algebraMap ℂ _ I := by
    calc
      WessSchwenkAlgebra.xBar (q := 2) (ℏ := 1) * WessSchwenkAlgebra.p -
          (2 : ℂ) • (WessSchwenkAlgebra.p * WessSchwenkAlgebra.xBar)
        = (-2 : ℂ) • (WessSchwenkAlgebra.p * WessSchwenkAlgebra.xBar -
            (2 : ℂ)⁻¹ • (WessSchwenkAlgebra.xBar * WessSchwenkAlgebra.p)) := by
              rw [smul_sub, smul_smul]; norm_num; abel
      _ = (-2 : ℂ) • algebraMap ℂ (WessSchwenkAlgebra 2 1) (-I * 2⁻¹ * 1) := hsc
      _ = algebraMap ℂ (WessSchwenkAlgebra 2 1) I := by
            rw [Algebra.smul_def, ← map_mul]
            congr 1
            ring
  rw [heq]
  intro hbad
  have hinj := RingHom.injective (algebraMap ℂ (WessSchwenkAlgebra 2 1)) hbad
  have hdiff : (I : ℂ) * (2 : ℂ)⁻¹ = 0 := by
    calc
      (I : ℂ) * (2 : ℂ)⁻¹ = I - I * (2 : ℂ)⁻¹ := by ring
      _ = I * (2 : ℂ)⁻¹ - I * (2 : ℂ)⁻¹ := by rw [← hinj]
      _ = 0 := sub_self _
  have h2 : (2 : ℂ)⁻¹ = 0 := (mul_eq_zero.mp hdiff).resolve_left I_ne_zero
  norm_num at h2

/-- Counterexample for Table 1 Row 1 (line 852): at Row 1's literal parameters
$(n, l, m, q, \Psi, \Pi, \Phi) = (1, 1, 1, 1, 1, 0, 1)$, the algebra
`NewQHeisenbergAlgebra 1 1 1 1 1 (fun _ _ _ => 1) 0 (fun _ _ _ => 1)` is nontrivial (via
`MvPolynomial (Fin 2) ℂ` with $X_\alpha = X_0, Y_\lambda = X_1, P_\beta = -i(\partial_0 +
\partial_1)$), yet $[\hat{x}_0, \hat{p}_1] = i \neq 0$ (violating Definition 1.2's
$\delta_{0,1} = 0$) and $[\hat{y}_0, \hat{p}_0] = i \neq 0$ (violating Remark 2.2's $\Phi = 0$). -/
theorem counterexample_table1_row1 :
    let Ψ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen := fun _ _ _ => 1
    let Φ : Fin 3 → Fin 3 → Fin 3 → FreeAlgebra ℂ NewQHeisenbergGen := fun _ _ _ => 1
    Nontrivial (NewQHeisenbergAlgebra 1 1 1 1 1 Ψ 0 Φ) ∧
      (NewQHeisenbergAlgebra.hx (q := 1) (ℏ := 1) (n := 1) (l := 1) (m := 1)
          (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 *
        NewQHeisenbergAlgebra.hp 1 -
      NewQHeisenbergAlgebra.hp 1 * NewQHeisenbergAlgebra.hx 0 ≠ 0) ∧
      (NewQHeisenbergAlgebra.hy (q := 1) (ℏ := 1) (n := 1) (l := 1) (m := 1)
          (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 *
        NewQHeisenbergAlgebra.hp 0 -
      NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0 ≠ 0) := by
  intro Ψ Φ
  let X2 : Fin 3 → Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    fun _ => LinearMap.mulLeft ℂ (MvPolynomial.X 0)
  let Y2 : Fin 3 → Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    fun _ => LinearMap.mulLeft ℂ (MvPolynomial.X 1)
  let d0 : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.pderiv (R := ℂ) (σ := Fin 2) 0 :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))
  let d1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.pderiv (R := ℂ) (σ := Fin 2) 1 :
      Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ))
  let P2 : Fin 3 → Module.End ℂ (MvPolynomial (Fin 2) ℂ) := fun _ => (-I) • (d0 + d1)
  let φ : NewQHeisenbergAlgebra 1 1 1 1 1 Ψ 0 Φ →ₐ[ℂ]
      Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    NewQHeisenbergAlgebra.lift X2 Y2 P2
      (fun _ _ _ => by
        simp only [zpow_one, one_smul, sub_self, zpow_zero, mul_one, Ψ, map_one,
          ← Algebra.algebraMap_eq_smul_one]
        apply LinearMap.ext
        intro f
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, X2, P2, d0, d1,
          LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.add_apply,
          Module.algebraMap_end_apply]
        change MvPolynomial.X 0 * ((-I) • (MvPolynomial.pderiv 0 f + MvPolynomial.pderiv 1 f)) -
            (-I) • (MvPolynomial.pderiv 0 (MvPolynomial.X 0 * f) +
              MvPolynomial.pderiv 1 (MvPolynomial.X 0 * f)) =
          I • f
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide), zero_mul, zero_add]
        simp only [MvPolynomial.smul_eq_C_mul, map_neg]
        ring)
      (fun _ _ _ => by
        simp only [zpow_one, one_smul, Pi.zero_apply, map_zero, smul_zero, X2, Y2]
        apply LinearMap.ext
        intro f
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
          LinearMap.zero_apply]
        ring)
      (fun _ _ _ => by
        simp only [zpow_one, one_smul, show (1 : ℤ) + 1 = 2 by norm_num, one_zpow, Φ, map_one,
          mul_one, ← Algebra.algebraMap_eq_smul_one]
        apply LinearMap.ext
        intro f
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, Y2, P2, d0, d1,
          LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.add_apply,
          Module.algebraMap_end_apply]
        change MvPolynomial.X 1 * ((-I) • (MvPolynomial.pderiv 0 f + MvPolynomial.pderiv 1 f)) -
            (-I) • (MvPolynomial.pderiv 0 (MvPolynomial.X 1 * f) +
              MvPolynomial.pderiv 1 (MvPolynomial.X 1 * f)) =
          I • f
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by decide), zero_mul, zero_add,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
        simp only [MvPolynomial.smul_eq_C_mul, map_neg]
        ring)
  have hnt : Nontrivial (NewQHeisenbergAlgebra 1 1 1 1 1 Ψ 0 Φ) :=
    RingHom.domain_nontrivial φ.toRingHom
  refine ⟨hnt, ?_, ?_⟩
  · have h := NewQHeisenbergAlgebra.rel_xp_one (q := 1) (ℏ := 1) (l := 1) (m := 1)
      (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 0 1
    rw [one_smul, show Ψ 0 0 1 = 1 from rfl, map_one, ← Algebra.algebraMap_eq_smul_one,
      mul_one] at h
    rw [h]
    intro h0
    have hinj := RingHom.injective (algebraMap ℂ (NewQHeisenbergAlgebra 1 1 1 1 1 Ψ 0 Φ))
      (h0.trans (map_zero _).symm)
    exact I_ne_zero hinj
  · have h := NewQHeisenbergAlgebra.rel_yp (q := 1) (ℏ := 1) (n := 1) (l := 1) (m := 1)
      (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 0 0
    have heq : NewQHeisenbergAlgebra.hy (q := 1) (ℏ := 1) (n := 1) (l := 1) (m := 1)
          (Ψ := Ψ) (piFn := 0) (Φ := Φ) 0 *
        NewQHeisenbergAlgebra.hp 0 -
        NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0 = algebraMap ℂ _ I := by
      simpa [Φ, Algebra.algebraMap_eq_smul_one] using h
    rw [heq]
    intro h0
    have hinj := RingHom.injective (algebraMap ℂ (NewQHeisenbergAlgebra 1 1 1 1 1 Ψ 0 Φ))
      (h0.trans (map_zero _).symm)
    exact I_ne_zero hinj

/-- Counterexample for Table 1 Row 2 (line 853): at literal Row 2 parameters
$(n, l, m, q, \Psi, \Pi, \Phi) = (0, 0, 0, 2, 0, 0, 0)$ with $\hbar = 1$, the algebra
`NewQHeisenbergAlgebra 2 1 0 0 0 0 0 0` is nontrivial (via `Module.End ℂ (List (Fin 3) →₀ ℂ) ×
Module.End ℂ (ℤ → ℂ)`), yet it violates Definition 1.2: $[\hat{x}_0, \hat{p}_0] = 0 \neq i\hbar$,
$[\hat{x}_0, \hat{x}_1] \neq 0$, and $[\hat{y}_0, \hat{p}_0] \neq 0$ (since $\hat{y}_0\hat{p}_0 =
2\hat{p}_0\hat{y}_0$). -/
theorem counterexample_table1_row2 :
    Nontrivial (NewQHeisenbergAlgebra 2 1 0 0 0 0 0 0) ∧
      (NewQHeisenbergAlgebra.hx (q := 2) (ℏ := 1) (n := 0) (l := 0) (m := 0)
          (Ψ := 0) (piFn := 0) (Φ := 0) 0 *
        NewQHeisenbergAlgebra.hp 0 -
      NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hx 0 ≠ algebraMap ℂ _ (I * 1)) ∧
      (NewQHeisenbergAlgebra.hx (q := 2) (ℏ := 1) (n := 0) (l := 0) (m := 0)
          (Ψ := 0) (piFn := 0) (Φ := 0) 0 *
        NewQHeisenbergAlgebra.hx 1 ≠
      NewQHeisenbergAlgebra.hx 1 * NewQHeisenbergAlgebra.hx 0) ∧
      (NewQHeisenbergAlgebra.hy (q := 2) (ℏ := 1) (n := 0) (l := 0) (m := 0)
          (Ψ := 0) (piFn := 0) (Φ := 0) 0 *
        NewQHeisenbergAlgebra.hp 0 -
      NewQHeisenbergAlgebra.hp 0 * NewQHeisenbergAlgebra.hy 0 ≠ 0) := by
  let Yz : Module.End ℂ (ℤ → ℂ) :=
    { toFun := fun f k => f (k + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Pz : Module.End ℂ (ℤ → ℂ) :=
    { toFun := fun f k => (2 : ℂ) ^ k * f k
      map_add' := fun u v => by ext k; simp [mul_add]
      map_smul' := fun c v => by ext k; simp; ring }
  let φ : NewQHeisenbergAlgebra 2 1 0 0 0 0 0 0 →ₐ[ℂ]
      Module.End ℂ (List (Fin 3) →₀ ℂ) × Module.End ℂ (ℤ → ℂ) :=
    NewQHeisenbergAlgebra.lift (fun α => (freeListCons α, 0)) (fun _ => (0, Yz))
      (fun _ => (0, Pz))
      (fun _ _ _ => by ext <;> simp)
      (fun _ _ _ => by ext <;> simp)
      (fun _ _ _ => by
        simp only [zpow_zero, one_smul, zero_add, zpow_one, Pi.zero_apply, map_zero, smul_zero]
        apply Prod.ext
        · simp
        · ext f k
          simp [Yz, Pz, zpow_add_one₀ (by norm_num : (2 : ℂ) ≠ 0)]
          ring)
  have hnt : Nontrivial (NewQHeisenbergAlgebra 2 1 0 0 0 0 0 0) :=
    RingHom.domain_nontrivial φ.toRingHom
  refine ⟨hnt, ?_, ?_, ?_⟩
  · have h := NewQHeisenbergAlgebra.rel_xp (q := 2) (ℏ := 1) (n := 0) (l := 0) (m := 0)
      (Ψ := 0) (piFn := 0) (Φ := 0) 0 0 0
    simp only [zpow_zero, one_smul, Pi.zero_apply, map_zero, smul_zero] at h
    rw [h]
    intro h0
    have hinj := RingHom.injective (algebraMap ℂ (NewQHeisenbergAlgebra 2 1 0 0 0 0 0 0))
      (h0.symm.trans (map_zero _).symm)
    rw [mul_one] at hinj
    exact I_ne_zero hinj
  · intro heq
    have hact := congrArg (fun a => ((φ a).1 (Finsupp.single [] 1)) [0, 1]) heq
    have hx0 : (φ (NewQHeisenbergAlgebra.hx 0)).1 = freeListCons 0 := by simp [φ]
    have hx1 : (φ (NewQHeisenbergAlgebra.hx 1)).1 = freeListCons 1 := by simp [φ]
    simp only [map_mul, Prod.fst_mul, hx0, hx1, mul_apply_eq_comp, freeListCons,
      Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
      Finsupp.single_apply] at hact
    simp at hact
  · intro heq
    have hact := congrArg (fun a => ((φ a).2 (fun _ => 1)) 0) heq
    have hy0 : (φ (NewQHeisenbergAlgebra.hy 0)).2 = Yz := by simp [φ]
    have hp0 : (φ (NewQHeisenbergAlgebra.hp 0)).2 = Pz := by simp [φ]
    simp only [map_sub, map_mul, Prod.snd_sub, Prod.snd_mul, hy0, hp0, LinearMap.sub_apply,
      mul_apply_eq_comp, Prod.snd_zero, map_zero, LinearMap.zero_apply, Pi.sub_apply,
      Pi.zero_apply, Yz, Pz, LinearMap.coe_mk, AddHom.coe_mk, zero_add, zpow_one, zpow_zero,
      mul_one] at hact
    norm_num at hact

/-- Counterexample for Table 1 Row 3 (line 854): in `WessOreExtension` at
$q = 4, q^{1/2} = 2, \hbar = 1$ (satisfying all Wess relations), setting $\Psi = 0$, $m = 0$, and
$\Pi = \hbar^2 \hat{\Lambda} q^{3/2}$ as in Table 1 Row 3 violates both eq. (39) and eq. (40). -/
theorem counterexample_table1_row3 :
    have hq4 : (4 : ℂ) ≠ 0 := by norm_num
    let X := WessOreExtension.x hq4 2 1
    let P := WessOreExtension.p hq4 2 1
    let L := WessOreExtension.lam hq4 2 1
    X * P - (4 : ℂ)⁻¹ • (P * X) ≠ 0 ∧
      ((4 : ℂ) ^ (0 : ℤ)) • (X * L) - L * X ≠
        (-I * (4 - 1 : ℂ) ^ (-1 : ℤ) * (1 : ℂ) ^ (-1 : ℤ) * (1 ^ 2 * 4 * 2)) • L := by
  intro hq4 X P L
  have hsq : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  constructor
  · have hxp := congrArg (fun z => (2 : ℂ)⁻¹ • z)
      (WessOreExtension.qHalf_xp_sub hq4 hsq hq0 (ℏ := 1))
    have h2 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hq0, one_smul, smul_smul, h2, smul_smul] at hxp
    change X * P - (4 : ℂ)⁻¹ • (P * X) = _ at hxp
    rw [hxp]
    intro h0
    have hc := congrArg
      (fun z => (OreExtension.coeff (OreExtension.coeff z 0) 0).coeff 1) h0
    simp only [WessOreExtension.lam_def, OreExtension.coeff_smul, OreExtension.coeff_C,
      ↓reduceIte, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, smul_eq_mul, mul_one,
      OreExtension.coeff_zero, Polynomial.coeff_zero] at hc
    norm_num [I_ne_zero] at hc
  · rw [zpow_zero, one_smul]
    have hlx : L * X = (4 : ℂ)⁻¹ • (X * L) := WessOreExtension.lam_mul_x hq4 2 1
    have hsub : X * L - L * X = (1 - (4 : ℂ)⁻¹) • (X * L) := by
      symm
      rw [sub_smul, one_smul, ← hlx]
    rw [hsub]
    intro heq
    have h1 := congrArg
      (fun z => (OreExtension.coeff (OreExtension.coeff z 1) 0).coeff 1) heq
    have hXL : X * L = OreExtension.monomial 1 ((4 : ℂ) • OreExtension.C Polynomial.X) := by
      dsimp only [X, L]
      rw [WessOreExtension.x_def, WessOreExtension.lam_def, OreExtension.X_mul_C, wessSigmaX_lam,
        wessDeltaX_lam, map_zero, add_zero, OreExtension.X_eq_monomial,
        OreExtension.C_mul_monomial, mul_one]
    rw [hXL] at h1
    simp only [L, WessOreExtension.lam_def, OreExtension.coeff_smul, OreExtension.coeff_monomial,
      OreExtension.coeff_C, ↓reduceIte, (by norm_num : ¬((1 : ℕ) = 0)),
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, smul_eq_mul, mul_one] at h1
    norm_num at h1

end ErrataCounterexamples

end Papers.arxiv_2506_04248
