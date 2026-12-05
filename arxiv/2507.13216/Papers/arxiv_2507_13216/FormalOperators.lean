module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216 (v2), https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.TreeDefs
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
import all Papers.arxiv_2507_13216.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Formal Operators, Summable Families, and Coarmould Foundations

This module formalizes §3.1, Remark `remNRcN` of §3.2, and the foundational results of §3.3 of
Fauvet–Menous–Sauzin (`arXiv:2507.13216v2`), developing the operator characterization of
tangent-to-identity formal automorphisms and general algebra endomorphisms, order-nondecreasing
derivations, the operator-level conjugation equations and component eigenvalue operators, the
continuity counterexample and repaired summability criterion for homogeneous operator families, and
the continuity, multi-homogeneity, order bound, uniqueness, and basic evaluations of Ecalle's
coarmould $D_\bullet(a)$.

## Main declarations

- `nonlinPartEquivKerJacobian`, `lemAlgAutom`, `lemAlgAutomEnd`, `lemAlgAutomNonlin`:
  bijections (`lemAlgAutom`) between $\tilde{\mathscr{G}}_{\nu, \mathrm{id}}$ and
  tangent-to-identity `ℂ`-algebra automorphisms (and endomorphisms) of $\mathbb{C}[[z]]$.
- `constantCoeff_apply_eq_zero_of_algHom`, `algHom_eq_compAlgHom`, `lemAlgEnd`:
  bijection extending `lemAlgAutom` from $(\mathbb{C}[[z]]_{\ge 1})^\nu$ onto all `ℂ`-algebra
  endomorphisms of $\mathbb{C}[[z]]$ (Remark at `L2055–2062` in `v2`).
- `lemDeriv`: bijection (`lemDeriv`) between $(\mathbb{C}[[z]]_{\ge 1})^\nu$ and
  order-nondecreasing `ℂ`-derivations of $\mathbb{C}[[z]]$.
- `prop_linoperators_diff`, `prop_linoperators_vf`: operator conjugacy characterizations
  (`eq:linqoperator`, `eq:linloperator`).
- `lem_somfam_counterexample`, `le_order_of_continuous_isMultiHomogeneous`, `somfamOp`,
  `lem_somfam`: counterexample showing `lem:somfam` fails without formal continuity, and
  the repaired summability criterion assuming continuity in `MvPowerSeries.WithPiTopology`.
- `diffEigVal`, `diffEigOp`, `diffEigOp_monomial_shift`, `diffEigOp_conj_iff`, `vfEigVal`,
  `vfEigOp`, `vfEigOp_monomial_shift`, `vfEigOp_conj_iff`: eigenvalue operators
  $L_q^{(i)}$, $\tilde{L}_\lambda^{(i)}$, non-resonance equivalences, monomial eigenvalue laws,
  and component conjugacy equivalences (Remark `remNRcN`).
- `coarmould_continuous`, `formalOp_ext_monomial`, `coarmould_isMultiHomogeneous`,
  `coarmouldTree_isMultiHomogeneous`, `coarmould_order_ge`, `coarmould_uniqueness`,
  `coarmould_one_eq_zero_of_ne_one`, `coarmould_X_eq_zero_of_two_le_deg`,
  `coarmould_bamboo_one_X`: foundational properties of $D_\bullet(a)$ (`lemdefDbulf`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2026_08_04.tex`.

- §3.1 (`\label{lemAlgAutom}`, Remark `L2055–2062` formalized by `lemAlgEnd`,
  Remark `\label{eq:linqoperator}` / `\label{eq:linloperator}` at `L2186–2209` replacing
  `prop:linoperators` and still proven by `prop_linoperators_diff` and `prop_linoperators_vf`,
  `\label{lem:somfam}` at `L2254–2270`).
- §3.2 (Remark `\label{remNRcN}` at `L2343–2418`: `\label{eqqnonrescN}`):
  `diffEigVal`, `diffEigOp`, `diffEigOp_monomial_shift`, `diffEigOp_conj_iff`,
  `vfEigVal`, `vfEigOp`, `vfEigOp_monomial_shift`, `vfEigOp_conj_iff`.
- §3.3 (`\label{lemdefDbulf}`, `L2680–2683` size-1 evaluation of `coarmould`).
- §3.4 (`L3095–3099` vanishing on `X_i` for `deg(F) ≥ 2`).

## Formalization notes

See `Papers/arxiv_2507_13216/README.md` (`## Formalization Notes`): `lem:somfam` (`L2254–2270` in
`v2`) still omits formal continuity of the linear operators $D_j$, which is required as shown by
`lem_somfam_counterexample`.
-/

namespace Papers.arxiv_2507_13216

public section

open scoped MvPowerSeries.WithPiTopology

/-! ### Tangent-to-identity algebra automorphisms (`lemAlgAutom`) -/

private lemma order_X_eq_one {ν : ℕ} (i : Fin ν) :
    (MvPowerSeries.X i : FormalSeries ν).order = 1 := by
  classical
  rw [MvPowerSeries.X_def]
  simpa using MvPowerSeries.order_monomial_of_ne_zero (σ := Fin ν) (R := ℂ)
    (d := Finsupp.single i 1) (a := (1 : ℂ)) one_ne_zero

private lemma degree_eq_one_exists_single {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree = 1) :
    ∃ j : σ, d = Finsupp.single j 1 := by
  have hmem : d ∈ Set.range (fun j : σ ↦ Finsupp.single j 1) := by
    rw [Finsupp.range_single_one]; exact hd
  rcases hmem with ⟨j, rfl⟩
  exact ⟨j, rfl⟩

private lemma natCast_two_le_order_of_mem_ker {ν : ℕ}
    {v : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hv : v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker) (i : Fin ν) :
    (2 : ℕ∞) ≤ (v i - MvPowerSeries.X i).order := by
  rw [MvPowerSeries.CoordAuto.mem_ker_jacobianHom_iff] at hv
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [map_sub]
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hdpos
  · obtain rfl := (Finsupp.degree_eq_zero_iff d).mp hd0
    simp [v.constantCoeff_apply i]
  · rcases degree_eq_one_exists_single (le_antisymm (Nat.lt_succ_iff.mp hd) hdpos) with ⟨j, rfl⟩
    have hvij := congrFun (congrFun hv i) j
    rw [MvPowerSeries.originJacobian_eq_coeff_single, Matrix.one_apply] at hvij
    classical
    rw [hvij, MvPowerSeries.coeff_X]
    simp [Finsupp.single_left_inj (one_ne_zero (α := ℕ)), eq_comm]

/-- Canonical equivalence between `NonlinPart ν` and `(CoordAuto.jacobianHom).ker`. -/
noncomputable def nonlinPartEquivKerJacobian (ν : ℕ) :
    NonlinPart ν ≃
      { v : MvPowerSeries.CoordAuto (Fin ν) ℂ //
        v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker } where
  toFun a := ⟨a.toCoordAuto, a.toCoordAuto_mem_ker⟩
  invFun v := ⟨fun i ↦ v.1 i - MvPowerSeries.X i, natCast_two_le_order_of_mem_ker v.2⟩
  left_inv a := by ext i : 2; simp [NonlinPart.toCoordAuto_apply]
  right_inv v := Subtype.ext (DFunLike.ext _ _ fun i ↦ by simp)

@[simp]
theorem nonlinPartEquivKerJacobian_apply {ν : ℕ} (a : NonlinPart ν) :
    (nonlinPartEquivKerJacobian ν a).1 = a.toCoordAuto := by rfl

@[simp]
theorem nonlinPartEquivKerJacobian_symm_apply {ν : ℕ}
    (v : { v : MvPowerSeries.CoordAuto (Fin ν) ℂ //
      v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker }) (i : Fin ν) :
    (nonlinPartEquivKerJacobian ν).symm v i = v.1 i - MvPowerSeries.X i := by rfl

private lemma isTangentToIdOp_compAlgHom_of_two_le_order {ν : ℕ}
    {v : Fin ν → FormalSeries ν} (hv₀ : ∀ i, MvPowerSeries.constantCoeff (v i) = 0)
    (hv₂ : ∀ i, (2 : ℕ∞) ≤ (v i - MvPowerSeries.X i).order) :
    IsTangentToIdOp (compAlgHom v hv₀).toLinearMap := by
  rw [isTangentToIdOp_def]
  intro φ
  by_cases hφ : φ = 0
  · subst hφ; simp only [map_zero, sub_zero, MvPowerSeries.order_zero, le_top]
  · have hfin : φ.order.toNat = φ.order := MvPowerSeries.ne_zero_iff_order_finite.mp hφ
    have hlip := MvPowerSeries.le_order_subst_sub_subst (k := φ.order.toNat) (n := 2) hfin.le
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hv₀)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero MvPowerSeries.constantCoeff_X)
      hv₀ MvPowerSeries.constantCoeff_X hv₂
    rw [MvPowerSeries.subst_self, id_eq] at hlip
    simp only [AlgHom.toLinearMap_apply, compAlgHom_apply]
    rw [← hfin]
    exact le_trans (by exact_mod_cast (by omega : φ.order.toNat + 1 ≤ 2 + φ.order.toNat - 1)) hlip

/-- Composition with `id + a` for `a : NonlinPart ν` is a tangent-to-identity operator. -/
theorem compAlgHom_nonlinPart_isTangentToIdOp {ν : ℕ} (a : NonlinPart ν) :
    IsTangentToIdOp
      (compAlgHom a.toCoordAuto a.toCoordAuto.constantCoeff_apply).toLinearMap :=
  isTangentToIdOp_compAlgHom_of_two_le_order a.toCoordAuto.constantCoeff_apply fun i ↦ by
    simpa [NonlinPart.toCoordAuto_apply] using a.order_ge_two i

/-- Composition with `v ∈ jacobianHom.ker` is a tangent-to-identity operator. -/
theorem compAlgHom_ker_isTangentToIdOp {ν : ℕ}
    {v : MvPowerSeries.CoordAuto (Fin ν) ℂ}
    (hv : v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker) :
    IsTangentToIdOp (compAlgHom v v.constantCoeff_apply).toLinearMap :=
  isTangentToIdOp_compAlgHom_of_two_le_order v.constantCoeff_apply
    (natCast_two_le_order_of_mem_ker hv)

private lemma algHom_coe_mvPolynomial_eq {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    {v : Fin ν → FormalSeries ν} (hv₀ : ∀ i, MvPowerSeries.constantCoeff (v i) = 0)
    (hX : ∀ i, Θ (MvPowerSeries.X i) = v i) (P : MvPolynomial (Fin ν) ℂ) :
    Θ (P : FormalSeries ν) = compAlgHom v hv₀ (P : FormalSeries ν) := by
  rw [compAlgHom_apply, MvPowerSeries.subst_coe]
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.coe_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    change Θ (algebraMap ℂ (FormalSeries ν) r) = algebraMap ℂ (FormalSeries ν) r
    exact Θ.commutes r
  | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp, hX i, MvPolynomial.aeval_X]

private lemma two_le_sub_X_order_of_isTangentToIdOp {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    (hΘ : IsTangentToIdOp Θ.toLinearMap) (i : Fin ν) :
    (2 : ℕ∞) ≤ (Θ (MvPowerSeries.X i) - MvPowerSeries.X i).order := by
  have h1 := (isTangentToIdOp_def _).mp hΘ (MvPowerSeries.X i)
  rwa [order_X_eq_one] at h1

/-- Every coordinate image `Θ (X i)` of a tangent-to-identity `ℂ`-algebra endomorphism `Θ` has
zero constant coefficient. -/
theorem constantCoeff_eq_zero_of_isTangentToIdOp {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    (hΘ : IsTangentToIdOp Θ.toLinearMap) (i : Fin ν) :
    MvPowerSeries.constantCoeff (Θ (MvPowerSeries.X i)) = 0 := by
  have hord := two_le_sub_X_order_of_isTangentToIdOp Θ hΘ i
  have hc0 : MvPowerSeries.coeff 0 (Θ (MvPowerSeries.X i) - MvPowerSeries.X i) = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by simp) hord)
  simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hc0

private lemma eq_zero_of_forall_nat_le_order {ν : ℕ} {f : FormalSeries ν}
    (h : ∀ N : ℕ, (N : ℕ∞) ≤ f.order) : f = 0 := by
  rw [← MvPowerSeries.order_eq_top_iff]
  by_contra hne
  have hfin : (f.order.toNat : ℕ∞) = f.order :=
    MvPowerSeries.ne_zero_iff_order_finite.mp fun hf0 ↦ hne (by rw [hf0, MvPowerSeries.order_zero])
  exact absurd (Nat.cast_le.mp ((h (f.order.toNat + 1)).trans_eq hfin.symm)) (by omega)

/-- Every tangent-to-identity `ℂ`-algebra endomorphism `Θ` of `FormalSeries ν` equals
`compAlgHom` at `fun i ↦ Θ (X i)` (`lemAlgAutom`). -/
theorem algHom_eq_compAlgHom_of_isTangentToIdOp {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    (hΘ : IsTangentToIdOp Θ.toLinearMap) :
    Θ = compAlgHom (fun i ↦ Θ (MvPowerSeries.X i))
      (constantCoeff_eq_zero_of_isTangentToIdOp Θ hΘ) := by
  let v := fun i ↦ Θ (MvPowerSeries.X i)
  have hv₀ := constantCoeff_eq_zero_of_isTangentToIdOp Θ hΘ
  have hCv := isTangentToIdOp_compAlgHom_of_two_le_order hv₀
    (two_le_sub_X_order_of_isTangentToIdOp Θ hΘ)
  rw [isTangentToIdOp_def] at hΘ hCv
  refine AlgHom.ext fun φ ↦ ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_nat_le_order fun N ↦ ?_
  let φN : FormalSeries ν := φ - (φ.truncTotal N : FormalSeries ν)
  have hφN : (N : ℕ∞) ≤ φN.order := MvPowerSeries.nat_le_order fun d hd ↦ by
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal φ hd, sub_self]
  have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ (Θ φN - φN).order :=
    le_trans (by push_cast; exact add_le_add hφN le_rfl) (hΘ φN)
  have h2 : ((N + 1 : ℕ) : ℕ∞) ≤ (compAlgHom v hv₀ φN - φN).order :=
    le_trans (by push_cast; exact add_le_add hφN le_rfl) (hCv φN)
  have hdiff : Θ φ - compAlgHom v hv₀ φ = (Θ φN - φN) - (compAlgHom v hv₀ φN - φN) := by
    have hP := algHom_coe_mvPolynomial_eq Θ hv₀ (fun _ ↦ rfl) (φ.truncTotal N)
    simp only [φN, map_sub, hP]; abel
  rw [hdiff]
  exact le_trans (by exact_mod_cast Nat.le_succ N) (MvPowerSeries.le_order_sub h1 h2)

/-- Any tangent-to-identity `ℂ`-algebra endomorphism of `FormalSeries ν` is automatically a
`ℂ`-algebra automorphism (`lemAlgAutom`). -/
noncomputable def algEquivOfIsTangentToIdOp {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    (hΘ : IsTangentToIdOp Θ.toLinearMap) :
    FormalSeries ν ≃ₐ[ℂ] FormalSeries ν :=
  let a : NonlinPart ν :=
    ⟨fun i ↦ Θ (MvPowerSeries.X i) - MvPowerSeries.X i,
      two_le_sub_X_order_of_isTangentToIdOp Θ hΘ⟩
  let eqv := MvPowerSeries.CoordAuto.substAlgEquiv a.toCoordAuto
  have heqv : ∀ ψ, eqv ψ = Θ ψ := fun ψ ↦ by
    have h1 := AlgHom.congr_fun (algHom_eq_compAlgHom_of_isTangentToIdOp Θ hΘ) ψ
    rw [compAlgHom_apply] at h1
    rw [h1]
    simp only [eqv, MvPowerSeries.CoordAuto.substAlgEquiv_apply]
    congr 1; funext i; simp [a, NonlinPart.toCoordAuto_apply]
  { toFun := Θ
    invFun := eqv.symm
    left_inv := fun φ ↦ by rw [← heqv φ]; exact eqv.left_inv φ
    right_inv := fun φ ↦ by rw [← heqv (eqv.symm φ)]; exact eqv.right_inv φ
    map_mul' := Θ.map_mul
    map_add' := Θ.map_add
    commutes' := Θ.commutes }

@[simp]
theorem algEquivOfIsTangentToIdOp_apply {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    (hΘ : IsTangentToIdOp Θ.toLinearMap) (φ : FormalSeries ν) :
    algEquivOfIsTangentToIdOp Θ hΘ φ = Θ φ := by rfl

/-- Bijection between `(CoordAuto.jacobianHom).ker` and tangent-to-identity `ℂ`-algebra
automorphisms of `FormalSeries ν` (`lemAlgAutom`). -/
noncomputable def lemAlgAutom (ν : ℕ) :
    { v : MvPowerSeries.CoordAuto (Fin ν) ℂ //
      v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker } ≃
      { Θ : FormalSeries ν ≃ₐ[ℂ] FormalSeries ν // IsTangentToIdOp Θ.toLinearMap } where
  toFun v := ⟨MvPowerSeries.CoordAuto.substAlgEquiv v.1, by
    convert compAlgHom_ker_isTangentToIdOp v.2 using 2
    exact LinearMap.ext fun φ ↦ by simp [MvPowerSeries.CoordAuto.substAlgEquiv_apply]⟩
  invFun Θ := nonlinPartEquivKerJacobian ν
    ⟨fun i ↦ Θ.1 (MvPowerSeries.X i) - MvPowerSeries.X i,
      two_le_sub_X_order_of_isTangentToIdOp (Θ.1 : FormalSeries ν →ₐ[ℂ] FormalSeries ν) Θ.2⟩
  left_inv v := Subtype.ext (DFunLike.ext _ _ fun i ↦ by
    simp [MvPowerSeries.CoordAuto.substAlgEquiv_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero v.1.constantCoeff_apply)])
  right_inv Θ := Subtype.ext (AlgEquiv.ext fun φ ↦ by
    have h1 := AlgHom.congr_fun
      (algHom_eq_compAlgHom_of_isTangentToIdOp (Θ.1 : FormalSeries ν →ₐ[ℂ] FormalSeries ν) Θ.2) φ
    simp only [compAlgHom_apply] at h1
    change MvPowerSeries.CoordAuto.substAlgEquiv _ φ =
      (Θ.1 : FormalSeries ν →ₐ[ℂ] FormalSeries ν) φ
    rw [MvPowerSeries.CoordAuto.substAlgEquiv_apply, h1]
    congr 1; funext i; simp [NonlinPart.toCoordAuto_apply])

@[simp]
theorem lemAlgAutom_apply {ν : ℕ}
    (v : { v : MvPowerSeries.CoordAuto (Fin ν) ℂ //
      v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker }) (φ : FormalSeries ν) :
    (lemAlgAutom ν v).1 φ = MvPowerSeries.subst (v.1 : Fin ν → FormalSeries ν) φ := by
  rw [lemAlgAutom]; exact MvPowerSeries.CoordAuto.substAlgEquiv_apply v.1 φ

/-- Bijection between `(CoordAuto.jacobianHom).ker` and tangent-to-identity `ℂ`-algebra
endomorphisms of `FormalSeries ν` (`lemAlgAutom`). -/
noncomputable def lemAlgAutomEnd (ν : ℕ) :
    { v : MvPowerSeries.CoordAuto (Fin ν) ℂ //
      v ∈ MvPowerSeries.CoordAuto.jacobianHom.ker } ≃
      { Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν // IsTangentToIdOp Θ.toLinearMap } where
  toFun v := ⟨compAlgHom v.1 v.1.constantCoeff_apply, compAlgHom_ker_isTangentToIdOp v.2⟩
  invFun Θ := nonlinPartEquivKerJacobian ν
    ⟨fun i ↦ Θ.1 (MvPowerSeries.X i) - MvPowerSeries.X i,
      two_le_sub_X_order_of_isTangentToIdOp Θ.1 Θ.2⟩
  left_inv v := Subtype.ext (DFunLike.ext _ _ fun i ↦ by
    simp [compAlgHom_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero v.1.constantCoeff_apply)])
  right_inv Θ := Subtype.ext (AlgHom.ext fun φ ↦ by
    have h1 := AlgHom.congr_fun (algHom_eq_compAlgHom_of_isTangentToIdOp Θ.1 Θ.2) φ
    simp only [compAlgHom_apply] at h1 ⊢
    rw [h1]; congr 1; funext i; simp [NonlinPart.toCoordAuto_apply])

/-- Bijection between `NonlinPart ν` and tangent-to-identity `ℂ`-algebra automorphisms of
`FormalSeries ν` (`lemAlgAutom`). -/
noncomputable def lemAlgAutomNonlin (ν : ℕ) :
    NonlinPart ν ≃
      { Θ : FormalSeries ν ≃ₐ[ℂ] FormalSeries ν // IsTangentToIdOp Θ.toLinearMap } :=
  (nonlinPartEquivKerJacobian ν).trans (lemAlgAutom ν)

@[simp]
theorem lemAlgAutomNonlin_apply {ν : ℕ} (a : NonlinPart ν) (φ : FormalSeries ν) :
    (lemAlgAutomNonlin ν a).1 φ =
      compAlgHom a.toCoordAuto a.toCoordAuto.constantCoeff_apply φ := by
  simp [lemAlgAutomNonlin, lemAlgAutom_apply, compAlgHom_apply]

/-! ### General `ℂ`-algebra endomorphisms (`L2055–2062`) -/

/-- Every coordinate image `Θ (X i)` of a `ℂ`-algebra endomorphism `Θ` of `FormalSeries ν`
has zero constant coefficient (`L2055–2062`). -/
theorem constantCoeff_apply_eq_zero_of_algHom {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν) (i : Fin ν) :
    MvPowerSeries.constantCoeff (Θ (MvPowerSeries.X i)) = 0 := by
  by_contra hc
  let c : ℂ := MvPowerSeries.constantCoeff (Θ (MvPowerSeries.X i))
  have hunit_el : IsUnit (MvPowerSeries.C c - MvPowerSeries.X i : FormalSeries ν) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_X, sub_zero]
    exact Ne.isUnit hc
  have hunit_im := hunit_el.map Θ
  rw [MvPowerSeries.isUnit_iff_constantCoeff] at hunit_im
  have hzero : MvPowerSeries.constantCoeff (Θ (MvPowerSeries.C c - MvPowerSeries.X i)) = 0 := by
    have hC : (MvPowerSeries.C c : FormalSeries ν) = algebraMap ℂ (FormalSeries ν) c := rfl
    rw [map_sub, hC, Θ.commutes, ← hC, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  rw [hzero] at hunit_im
  exact not_isUnit_zero hunit_im

private lemma algHom_mem_varsIdeal_pow {ν : ℕ} (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν)
    {N : ℕ} {r : FormalSeries ν} (hr : r ∈ MvPowerSeries.varsIdeal (Fin ν) ℂ ^ N) :
    Θ r ∈ MvPowerSeries.varsIdeal (Fin ν) ℂ ^ N := by
  have hle : Ideal.map Θ.toRingHom (MvPowerSeries.varsIdeal (Fin ν) ℂ) ≤
      MvPowerSeries.varsIdeal (Fin ν) ℂ := by
    rw [MvPowerSeries.varsIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have htrunc : ((Θ (MvPowerSeries.X i)).truncTotal 1 : MvPolynomial (Fin ν) ℂ) = 0 := by
      ext d
      rw [MvPowerSeries.coeff_truncTotal_eq_ite]
      split_ifs with hd
      · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
        simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
          constantCoeff_apply_eq_zero_of_algHom Θ i
      · simp
    have hmem := MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow (Θ (MvPowerSeries.X i)) 1
    rwa [htrunc, MvPolynomial.coe_zero, sub_zero, pow_one] at hmem
  have hpow : Ideal.map Θ.toRingHom (MvPowerSeries.varsIdeal (Fin ν) ℂ ^ N) ≤
      MvPowerSeries.varsIdeal (Fin ν) ℂ ^ N := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono hle N
  exact hpow (Ideal.mem_map_of_mem Θ.toRingHom hr)

/-- Every `ℂ`-algebra endomorphism `Θ` of `FormalSeries ν` equals `compAlgHom` at
`fun i ↦ Θ (X i)` (`L2055–2062`). -/
theorem algHom_eq_compAlgHom {ν : ℕ} (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν) :
    Θ = compAlgHom (fun i ↦ Θ (MvPowerSeries.X i))
      (constantCoeff_apply_eq_zero_of_algHom Θ) := by
  let v := fun i ↦ Θ (MvPowerSeries.X i)
  have hv₀ := constantCoeff_apply_eq_zero_of_algHom Θ
  refine AlgHom.ext fun φ ↦ MvPowerSeries.ext fun d ↦ ?_
  let P : MvPolynomial (Fin ν) ℂ := φ.truncTotal (d.degree + 1)
  let r : FormalSeries ν := φ - (P : FormalSeries ν)
  have hr : r ∈ MvPowerSeries.varsIdeal (Fin ν) ℂ ^ (d.degree + 1) :=
    MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow φ (d.degree + 1)
  have h1 : MvPowerSeries.coeff d (Θ r) = 0 := MvPowerSeries.coeff_eq_zero_of_mem_varsIdeal_pow
    (algHom_mem_varsIdeal_pow Θ hr) d (Nat.lt_succ_self d.degree)
  have h2 : MvPowerSeries.coeff d (compAlgHom v hv₀ r) = 0 :=
    MvPowerSeries.coeff_eq_zero_of_mem_varsIdeal_pow
      (algHom_mem_varsIdeal_pow (compAlgHom v hv₀) hr) d (Nat.lt_succ_self d.degree)
  have hP := algHom_coe_mvPolynomial_eq Θ hv₀ (fun _ ↦ rfl) P
  have hφ : φ = (P : FormalSeries ν) + r := (add_sub_cancel _ _).symm
  rw [hφ, map_add, map_add, map_add, map_add, h1, h2, hP, add_zero]

/-- Bijection between `(ℂ[[z]]_{≥ 1})^ν` and all `ℂ`-algebra endomorphisms of `FormalSeries ν`
(`L2055–2062`). -/
noncomputable def lemAlgEnd (ν : ℕ) :
    { v : Fin ν → FormalSeries ν // ∀ i, MvPowerSeries.constantCoeff (v i) = 0 } ≃
      (FormalSeries ν →ₐ[ℂ] FormalSeries ν) where
  toFun v := compAlgHom v.1 v.2
  invFun Θ := ⟨fun i ↦ Θ (MvPowerSeries.X i), constantCoeff_apply_eq_zero_of_algHom Θ⟩
  left_inv v := Subtype.ext (funext fun i ↦ by
    simp [compAlgHom_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero v.2)])
  right_inv Θ := (algHom_eq_compAlgHom Θ).symm

theorem lemAlgEnd_def {ν : ℕ}
    (v : { v : Fin ν → FormalSeries ν // ∀ i, MvPowerSeries.constantCoeff (v i) = 0 }) :
    lemAlgEnd ν v = compAlgHom v.1 v.2 := by rfl

@[simp]
theorem lemAlgEnd_apply {ν : ℕ}
    (v : { v : Fin ν → FormalSeries ν // ∀ i, MvPowerSeries.constantCoeff (v i) = 0 })
    (φ : FormalSeries ν) : lemAlgEnd ν v φ = MvPowerSeries.subst v.1 φ := by
  rw [lemAlgEnd_def, compAlgHom_apply]

@[simp]
theorem lemAlgEnd_symm_apply {ν : ℕ}
    (Θ : FormalSeries ν →ₐ[ℂ] FormalSeries ν) (i : Fin ν) :
    ((lemAlgEnd ν).symm Θ).1 i = Θ (MvPowerSeries.X i) := by rfl

/-- `compAlgHom` (and hence `lemAlgEnd`) reverses formal substitution composition:
`C_{v ∘ w} = C_w ∘ C_v` (`L2055–2062`). -/
theorem compAlgHom_substComp {ν : ℕ} (v w : Fin ν → FormalSeries ν)
    (hv : ∀ i, MvPowerSeries.constantCoeff (v i) = 0)
    (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = 0) :
    compAlgHom (MvPowerSeries.substComp v w)
        (fun i ↦ (MvPowerSeries.constantCoeff_substComp v hw i).trans (hv i)) =
      (compAlgHom w hw).comp (compAlgHom v hv) := by
  refine AlgHom.ext fun φ ↦ ?_
  simp only [AlgHom.comp_apply, compAlgHom_apply]; rw [MvPowerSeries.substComp_def]
  exact (MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hv)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hw) φ).symm

/-! ### Order-nondecreasing derivations (`lemDeriv`) -/

private lemma le_order_pderiv_nat {ν : ℕ} (i : Fin ν) {k : ℕ} {φ : FormalSeries ν}
    (hk : (k : ℕ∞) ≤ φ.order) : ((k - 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.pderiv i φ).order := by
  refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
  rw [MvPowerSeries.coeff_pderiv]
  have hdeg : ((d + Finsupp.single i 1).degree : ℕ∞) < (k : ℕ∞) := by
    rw [map_add, Finsupp.degree_single]
    exact_mod_cast (by omega : d.degree + 1 < k)
  rw [MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hdeg hk), zero_mul]

/-- The formal vector field derivation `X_v = ∑_i v_i ∂_i` is order-nondecreasing whenever each
component `v_i` has zero constant term. -/
theorem isOrderNondecreasing_derivOp {ν : ℕ} {v : Fin ν → FormalSeries ν}
    (hv : ∀ i, MvPowerSeries.constantCoeff (v i) = 0) :
    IsOrderNondecreasing (derivOp v).toLinearMap := by
  rw [isOrderNondecreasing_def]
  intro φ
  by_cases hφ : φ = 0
  · subst hφ; simp
  · have hfin : φ.order.toNat = φ.order := MvPowerSeries.ne_zero_iff_order_finite.mp hφ
    have hk : ((φ.order.toNat : ℕ) : ℕ∞) ≤ φ.order := hfin.le
    rw [← hfin]
    refine MvPowerSeries.nat_le_order fun d hd ↦ ?_
    simp only [Derivation.coeFn_coe, derivOp_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases Nat.eq_zero_or_pos φ.order.toNat with h0 | hpos
    · omega
    · have hv1 := MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hv i)
      have hmul : ((φ.order.toNat : ℕ) : ℕ∞) ≤ (v i * MvPowerSeries.pderiv i φ).order := by
        have hsum : ((φ.order.toNat : ℕ) : ℕ∞) ≤ 1 + ((φ.order.toNat - 1 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : φ.order.toNat ≤ 1 + (φ.order.toNat - 1))
        exact le_trans hsum (le_trans (add_le_add hv1 (le_order_pderiv_nat i hk))
          MvPowerSeries.le_order_mul)
      exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hmul)

/-- For an order-nondecreasing derivation `D`, each coordinate value `D (X i)` has zero constant
coefficient. -/
theorem constantCoeff_deriv_X_eq_zero_of_isOrderNondecreasing {ν : ℕ}
    {D : Derivation ℂ (FormalSeries ν) (FormalSeries ν)}
    (hD : IsOrderNondecreasing D.toLinearMap) (i : Fin ν) :
    MvPowerSeries.constantCoeff (D (MvPowerSeries.X i)) = 0 := by
  have hord := (isOrderNondecreasing_def _).mp hD (MvPowerSeries.X i)
  rw [order_X_eq_one] at hord
  exact MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp hord

/-- Bijection between `(ℂ[[z]]_{≥ 1})^ν` and order-nondecreasing `ℂ`-derivations of
`FormalSeries ν` (`lemDeriv`). -/
noncomputable def lemDeriv (ν : ℕ) :
    { v : Fin ν → FormalSeries ν // ∀ i, MvPowerSeries.constantCoeff (v i) = 0 } ≃
      { D : Derivation ℂ (FormalSeries ν) (FormalSeries ν) //
        IsOrderNondecreasing D.toLinearMap } where
  toFun v := ⟨derivOp v.1, isOrderNondecreasing_derivOp v.2⟩
  invFun D := ⟨fun i ↦ D.1 (MvPowerSeries.X i),
    constantCoeff_deriv_X_eq_zero_of_isOrderNondecreasing D.2⟩
  left_inv v := Subtype.ext (funext fun i ↦ by
    classical simp [derivOp_apply, MvPowerSeries.pderiv_X, Pi.single_apply])
  right_inv D := Subtype.ext (MvPowerSeries.derivation_ext fun i ↦ by
    classical simp [derivOp_apply, MvPowerSeries.pderiv_X, Pi.single_apply])

@[simp]
theorem lemDeriv_apply {ν : ℕ}
    (v : { v : Fin ν → FormalSeries ν // ∀ i, MvPowerSeries.constantCoeff (v i) = 0 }) :
    (lemDeriv ν v).1 = derivOp v.1 := by rfl

@[simp]
theorem lemDeriv_symm_apply {ν : ℕ}
    (D : { D : Derivation ℂ (FormalSeries ν) (FormalSeries ν) //
      IsOrderNondecreasing D.toLinearMap }) (i : Fin ν) :
    ((lemDeriv ν).symm D).1 i = D.1 (MvPowerSeries.X i) := by rfl

/-! ### Linearization equations as operator identities (`prop:linoperators`) -/

/-- Equivalence between the formal diffeomorphism conjugacy equation `R_q ∘ (id + a) ∘ h = h ∘ R_q`
and the operator identity `M_q C_h M_q⁻¹ = C_h C_{id+a}` (`prop:linoperators`,
`eq:linqoperator`). -/
theorem prop_linoperators_diff {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0)
    (a : NonlinPart ν) (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    diagCoordAuto hq * a.toCoordAuto * h = h * diagCoordAuto hq ↔
      (diagCompOp hq).toLinearMap ∘ₗ
          (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ
          (diagCompOp hq).symm.toLinearMap =
        (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ
          (compAlgHom a.toCoordAuto a.toCoordAuto.constantCoeff_apply).toLinearMap := by
  have hcompEq : ∀ (v : MvPowerSeries.CoordAuto (Fin ν) ℂ),
      (compAlgHom v v.constantCoeff_apply).toLinearMap =
        (MvPowerSeries.CoordAuto.substAlgEquiv v).toLinearMap := fun v ↦
    LinearMap.ext fun φ ↦ by simp [MvPowerSeries.CoordAuto.substAlgEquiv_apply]
  have hMq : diagCompOp hq = MvPowerSeries.CoordAuto.substAlgEquiv (diagCoordAuto hq) := rfl
  rw [hcompEq h, hcompEq a.toCoordAuto]
  constructor
  · intro hconj
    have heqv := congrArg MvPowerSeries.CoordAuto.substAlgEquiv hconj
    rw [MvPowerSeries.CoordAuto.substAlgEquiv_mul, MvPowerSeries.CoordAuto.substAlgEquiv_mul,
      MvPowerSeries.CoordAuto.substAlgEquiv_mul, ← hMq] at heqv
    refine LinearMap.ext fun φ ↦ ?_
    have h1 := congrArg (fun e : FormalSeries ν ≃ₐ[ℂ] FormalSeries ν ↦ e ((diagCompOp hq).symm φ))
      heqv
    simpa [AlgEquiv.mul_apply] using h1.symm
  · intro hop
    apply MvPowerSeries.CoordAuto.algEquivHom_injective
    apply Equiv.injective (Equiv.inv (FormalSeries ν ≃ₐ[ℂ] FormalSeries ν))
    have hsubst : MvPowerSeries.CoordAuto.substAlgEquiv (diagCoordAuto hq * a.toCoordAuto * h) =
        MvPowerSeries.CoordAuto.substAlgEquiv (h * diagCoordAuto hq) := by
      rw [MvPowerSeries.CoordAuto.substAlgEquiv_mul, MvPowerSeries.CoordAuto.substAlgEquiv_mul,
        MvPowerSeries.CoordAuto.substAlgEquiv_mul, ← hMq]
      refine AlgEquiv.ext fun φ ↦ ?_
      have h1 := congrArg (fun T : FormalOp ν ↦ T (diagCompOp hq φ)) hop
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at h1
      simpa [AlgEquiv.mul_apply] using h1.symm
    simpa [MvPowerSeries.CoordAuto.algEquivHom_def] using congrArg AlgEquiv.symm hsubst

private noncomputable def conjDerivation {ν : ℕ}
    (Θ : FormalSeries ν ≃ₐ[ℂ] FormalSeries ν)
    (D : Derivation ℂ (FormalSeries ν) (FormalSeries ν)) :
    Derivation ℂ (FormalSeries ν) (FormalSeries ν) where
  toLinearMap := Θ.symm.toLinearMap ∘ₗ D.toLinearMap ∘ₗ Θ.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' φ ψ := by simp [Derivation.leibniz, smul_eq_mul]

/-- Equivalence between the vector field conjugacy equation `L_λ(h_i) = C_h(λ_i z_i + a_i)` and
the commutator identity `[L_λ, C_h] = C_h ∘ X_a` (`prop:linoperators`, `eq:linloperator`). -/
theorem prop_linoperators_vf {ν : ℕ} (lam : Fin ν → ℂ) (a : NonlinPart ν)
    (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    (linearDiagDeriv lam).toLinearMap ∘ₗ (compAlgHom h h.constantCoeff_apply).toLinearMap -
        (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ (linearDiagDeriv lam).toLinearMap =
      (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ (derivOp a).toLinearMap ↔
      ∀ i : Fin ν,
        linearDiagDeriv lam (h i) =
          compAlgHom h h.constantCoeff_apply (diagLinearFamily lam i + a i) := by
  let Ch : FormalSeries ν ≃ₐ[ℂ] FormalSeries ν := MvPowerSeries.CoordAuto.substAlgEquiv h
  have hCh : ∀ φ, compAlgHom h h.constantCoeff_apply φ = Ch φ := fun φ ↦ by
    simp [Ch, MvPowerSeries.CoordAuto.substAlgEquiv_apply]
  have hChLin : (compAlgHom h h.constantCoeff_apply).toLinearMap = Ch.toLinearMap :=
    LinearMap.ext hCh
  let Dconj := conjDerivation Ch (linearDiagDeriv lam)
  let Dsum := linearDiagDeriv lam + derivOp a
  have hXi : ∀ i : Fin ν, Ch (MvPowerSeries.X i) = h i := fun i ↦ by
    simp [Ch, MvPowerSeries.CoordAuto.substAlgEquiv_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_apply)]
  have hDsum : ∀ i : Fin ν, Dsum (MvPowerSeries.X i) = diagLinearFamily lam i + a i := fun i ↦ by
    classical
    simp [Dsum, add_apply, linearDiagDeriv_apply, derivOp_apply, MvPowerSeries.pderiv_X,
      Pi.single_apply, diagLinearFamily_apply]
  have hEquiv₁ : (linearDiagDeriv lam).toLinearMap ∘ₗ Ch.toLinearMap -
      Ch.toLinearMap ∘ₗ (linearDiagDeriv lam).toLinearMap =
      Ch.toLinearMap ∘ₗ (derivOp a).toLinearMap ↔ Dconj = Dsum := by
    constructor
    · intro heq
      refine Derivation.ext fun φ ↦ ?_
      have h1 := congrArg (fun T : FormalOp ν ↦ Ch.symm (T φ)) heq
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        Derivation.coeFn_coe, AlgEquiv.symm_apply_apply, map_sub] at h1
      change Ch.symm (linearDiagDeriv lam (Ch φ)) = Dsum φ
      rw [add_apply, ← sub_eq_iff_eq_add']; exact h1
    · intro hD
      refine LinearMap.ext fun φ ↦ ?_
      have h1 := congrArg (fun D : Derivation ℂ (FormalSeries ν) (FormalSeries ν) ↦ Ch (D φ)) hD
      change Ch (Ch.symm (linearDiagDeriv lam (Ch φ))) = Ch (linearDiagDeriv lam φ + derivOp a φ)
        at h1
      rw [Ch.apply_symm_apply, map_add] at h1
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        Derivation.coeFn_coe]
      rw [h1]; abel
  have hEquiv₂ : Dconj = Dsum ↔ ∀ i : Fin ν,
      linearDiagDeriv lam (h i) = Ch (diagLinearFamily lam i + a i) := by
    constructor
    · intro hD i
      have h1 := congrArg (fun D : Derivation ℂ (FormalSeries ν) (FormalSeries ν) ↦
        Ch (D (MvPowerSeries.X i))) hD
      change Ch (Ch.symm (linearDiagDeriv lam (Ch (MvPowerSeries.X i)))) =
        Ch (Dsum (MvPowerSeries.X i)) at h1
      rwa [Ch.apply_symm_apply, hXi i, hDsum i] at h1
    · intro hall
      refine MvPowerSeries.derivation_ext fun i ↦ ?_
      change Ch.symm (linearDiagDeriv lam (Ch (MvPowerSeries.X i))) = Dsum (MvPowerSeries.X i)
      rw [hXi i, hDsum i, hall i, Ch.symm_apply_apply]
  rw [hChLin]; simpa [hCh] using hEquiv₁.trans hEquiv₂

/-! ### Summability criterion `lem:somfam`: counterexample and continuity-repaired form -/

/-- Counterexample showing that `lem:somfam` fails without formal continuity of the operators
`D_j`: there exists a family of `n_j`-homogeneous `ℂ`-linear operators `(D_j)_{j ∈ ℕ}` on
`FormalSeries 1` with `|n_j| ≥ 0` and finite level sets `{j | |n_j| = k}`, and a power series
`φ₀`, such that `(D_j φ₀)` is neither summable in `MvPowerSeries.WithPiTopology` nor of order
tending to `∞`. -/
theorem lem_somfam_counterexample :
    ∃ (D : ℕ → FormalOp 1) (n : ℕ → (Fin 1 → ℤ)) (φ₀ : FormalSeries 1),
      (∀ j, IsMultiHomogeneous (D j) (n j)) ∧
      (∀ j, 0 ≤ vecSum (n j)) ∧
      (∀ k : ℕ, Set.Finite { j : ℕ | vecSum (n j) = (k : ℤ) }) ∧
      ¬ Summable (fun j ↦ D j φ₀) ∧
      ∃ k : ℕ, ¬ Set.Finite { j : ℕ | (D j φ₀).order ≤ (k : ℕ∞) } := by
  let polySub : Submodule ℂ (FormalSeries 1) :=
    Submodule.span ℂ (Set.range fun m : Fin 1 →₀ ℕ ↦ MvPowerSeries.monomial m (1 : ℂ))
  have hpoly_fin : ∀ f ∈ polySub, Set.Finite { m : Fin 1 →₀ ℕ | MvPowerSeries.coeff m f ≠ 0 } := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨m, rfl⟩
      refine (Set.finite_singleton m).subset fun d hd ↦ ?_
      classical
      rw [Set.mem_ofPred_eq, MvPowerSeries.coeff_monomial] at hd
      exact Set.mem_singleton_iff.mpr (by
        by_contra hdm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdm)] at hd
        exact hd rfl)
    | zero => simp
    | add x y _ _ hx hy =>
      refine (hx.union hy).subset fun d hd ↦ ?_
      rw [Set.mem_ofPred_eq, map_add] at hd
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hd (by rw [hnot.1, hnot.2, add_zero])
    | smul c x _ hx =>
      refine hx.subset fun d hd ↦ ?_
      rw [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at hd
      intro hx0; exact hd (by rw [hx0, mul_zero])
  let φ₀ : FormalSeries 1 := ∑' k : ℕ, (MvPowerSeries.X (0 : Fin 1) : FormalSeries 1) ^ k
  have hφ₀_sum : Summable fun k : ℕ ↦ (MvPowerSeries.X (0 : Fin 1) : FormalSeries 1) ^ k :=
    MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
      (MvPowerSeries.constantCoeff_X (s := (0 : Fin 1)))
  have hφ₀_coeff : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 k) φ₀ = (1 : ℂ) := fun k ↦ by
    have hmap := hφ₀_sum.hasSum.map (MvPowerSeries.coeff (Finsupp.single 0 k)).toAddMonoidHom
      (MvPowerSeries.WithPiTopology.continuous_coeff ℂ (Finsupp.single 0 k))
    refine hmap.unique ?_
    have heq : (fun j : ℕ ↦ MvPowerSeries.coeff (Finsupp.single 0 k)
          ((MvPowerSeries.X (0 : Fin 1) : FormalSeries 1) ^ j)) =
        fun j : ℕ ↦ if j = k then (1 : ℂ) else 0 := funext fun j ↦ by
      classical
      rw [MvPowerSeries.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by simpa using (congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h1).symm) h2
      · subst h2; exact absurd rfl h1
      · rfl
    exact (hasSum_ite_eq k (1 : ℂ)).congr_fun fun j ↦ congrFun heq j
  have hφ₀_notMem : φ₀ ∉ polySub := fun hmem ↦ by
    have hinj : Function.Injective (fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k) := fun _ _ h ↦ by
      simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    have hsub : (fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k) '' Set.univ ⊆
        { m : Fin 1 →₀ ℕ | MvPowerSeries.coeff m φ₀ ≠ 0 } := by
      rintro _ ⟨k, _, rfl⟩; rw [Set.mem_ofPred_eq, hφ₀_coeff k]; exact one_ne_zero
    exact Set.infinite_univ
      (((hpoly_fin φ₀ hmem).subset hsub).of_finite_image fun _ _ _ _ h ↦ hinj h)
  obtain ⟨ℓ, hℓpoly, hℓφ⟩ :=
    LinearMap.exists_extend_of_notMem (0 : polySub →ₗ[ℂ] ℂ) hφ₀_notMem (1 : ℂ)
  let D : ℕ → FormalOp 1 := fun _ ↦ (Algebra.linearMap ℂ (FormalSeries 1)) ∘ₗ ℓ
  let n : ℕ → (Fin 1 → ℤ) := fun j _ ↦ (j : ℤ)
  refine ⟨D, n, φ₀, ?_, ?_, ?_, ?_, 0, ?_⟩
  · intro j
    rw [isMultiHomogeneous_def]
    intro m; refine ⟨0, ?_⟩
    have hm : MvPowerSeries.monomial m (1 : ℂ) ∈ polySub :=
      Submodule.subset_span (Set.mem_range_self m)
    have hℓ0 : ℓ (MvPowerSeries.monomial m 1) = 0 := by
      simpa using congrArg (fun f : polySub →ₗ[ℂ] ℂ ↦ f ⟨MvPowerSeries.monomial m 1, hm⟩) hℓpoly
    simp only [D, LinearMap.comp_apply, hℓ0, map_zero]
    split_ifs <;> simp
  · intro j; simp [n, vecSum_def]
  · intro k
    refine (Set.finite_singleton k).subset fun j hj ↦ ?_
    simp only [n, vecSum_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Set.mem_ofPred_eq] at hj
    exact Set.mem_singleton_iff.mpr (Int.ofNat.inj hj)
  · intro hsum
    have hsum0 := hsum.map (MvPowerSeries.coeff (R := ℂ) (0 : Fin 1 →₀ ℕ)).toAddMonoidHom
      (MvPowerSeries.WithPiTopology.continuous_coeff ℂ (0 : Fin 1 →₀ ℕ))
    have hconst : Summable (fun _ : ℕ ↦ (1 : ℂ)) := by
      convert hsum0 using 1
      funext j
      have hD1 : D j φ₀ = (1 : FormalSeries 1) := by simp [D, hℓφ]
      change (1 : ℂ) = MvPowerSeries.coeff (R := ℂ) (0 : Fin 1 →₀ ℕ) (D j φ₀)
      rw [hD1]; simp
    have htend := hconst.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at htend
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
  · have hord1 : (1 : FormalSeries 1).order ≤ 0 := by
      simpa using MvPowerSeries.order_le (f := (1 : FormalSeries 1)) (d := 0) (by simp)
    have hsub : Set.univ ⊆ { j : ℕ | (D j φ₀).order ≤ (0 : ℕ∞) } := fun j _ ↦ by
      have hD1 : D j φ₀ = (1 : FormalSeries 1) := by simp [D, hℓφ]
      rw [Set.mem_ofPred_eq, hD1]; exact hord1
    exact fun hfin ↦ Set.infinite_univ (hfin.subset hsub)

/-- A continuous `n`-homogeneous operator with `|n| ≥ 0` shifts total order by at least `|n|`. -/
theorem le_order_of_continuous_isMultiHomogeneous {ν : ℕ} {D : FormalOp ν} {n : Fin ν → ℤ}
    (hD : IsMultiHomogeneous D n) (hDc : Continuous D) (hn : 0 ≤ vecSum n)
    (φ : FormalSeries ν) :
    φ.order + ((vecSum n).toNat : ℕ∞) ≤ (D φ).order := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · have hfin : φ.order.toNat = φ.order := MvPowerSeries.ne_zero_iff_order_finite.mp hφ
    rw [← hfin]
    have hcast : ((φ.order.toNat : ℕ) : ℕ∞) + ((vecSum n).toNat : ℕ∞) =
        ((φ.order.toNat + (vecSum n).toNat : ℕ) : ℕ∞) := by push_cast; rfl
    rw [hcast]
    refine MvPowerSeries.nat_le_order fun e he ↦ ?_
    have hhas :=
      ((MvPowerSeries.WithPiTopology.hasSum_of_monomials_self φ).map D.toAddMonoidHom hDc).map
        (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
        (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
    refine hhas.unique ?_
    have hzero : ∀ m : Fin ν →₀ ℕ,
        MvPowerSeries.coeff e (D (MvPowerSeries.monomial m (MvPowerSeries.coeff m φ))) = 0 := by
      intro m
      have hsm : MvPowerSeries.monomial m (MvPowerSeries.coeff m φ) =
          MvPowerSeries.coeff m φ • MvPowerSeries.monomial m (1 : ℂ) := by
        rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      rw [hsm, map_smul, map_smul, smul_eq_mul]
      by_cases hmφ : MvPowerSeries.coeff m φ = 0
      · rw [hmφ, zero_mul]
      · rcases (isMultiHomogeneous_def _ _).mp hD m with ⟨c, hc⟩
        rw [hc]
        split_ifs with hsh
        · classical
          rw [MvPowerSeries.coeff_monomial]
          split_ifs with hme
          · exfalso
            have hm_le : φ.order.toNat ≤ m.degree :=
              Nat.cast_le.mp (hfin.symm ▸ MvPowerSeries.order_le hmφ)
            have hedeg : (e.degree : ℤ) = (m.degree : ℤ) + vecSum n := by
              rw [← vecSum_natToIntVec e, ← vecSum_natToIntVec m, ← vecSum_add]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [natToIntVec_apply, Pi.add_apply, hme]
              exact shiftExponent_apply_of_nonneg hsh i
            omega
          · rw [mul_zero]
        · rw [MvPowerSeries.coeff_zero, mul_zero]
    exact hasSum_zero.congr_fun fun m ↦ hzero m

private lemma somfam_finite_vecSum_le {J : Type*} {ν : ℕ} {n : J → Fin ν → ℤ}
    (hNonneg : ∀ j, 0 ≤ vecSum (n j))
    (hFin : ∀ k : ℕ, Set.Finite { j : J | vecSum (n j) = (k : ℤ) }) (k : ℕ) :
    Set.Finite { j : J | vecSum (n j) ≤ (k : ℤ) } := by
  have hsub : { j : J | vecSum (n j) ≤ (k : ℤ) } ⊆
      ⋃ m ∈ (Finset.range (k + 1) : Set ℕ), { j : J | vecSum (n j) = (m : ℤ) } := by
    intro j hj
    rw [Set.mem_ofPred_eq] at hj
    have h0 := hNonneg j
    refine Set.mem_biUnion (Finset.mem_range.mpr (by omega : (vecSum (n j)).toNat < k + 1)) ?_
    rw [Set.mem_ofPred_eq]; omega
  exact (Finset.finite_toSet (Finset.range (k + 1))).biUnion (fun m _ ↦ hFin m) |>.subset hsub

private lemma somfam_coeff_eq_zero_of_lt {ν : ℕ} {D : FormalOp ν} {n : Fin ν → ℤ}
    (hD : IsMultiHomogeneous D n) (hDc : Continuous D) (hn : 0 ≤ vecSum n)
    (φ : FormalSeries ν) {e : Fin ν →₀ ℕ} (he : (e.degree : ℤ) < vecSum n) :
    MvPowerSeries.coeff e (D φ) = 0 := by
  refine MvPowerSeries.coeff_of_lt_order ?_
  have h2 : ((vecSum n).toNat : ℕ∞) ≤ (D φ).order :=
    le_trans le_add_self (le_order_of_continuous_isMultiHomogeneous hD hDc hn φ)
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : e.degree < (vecSum n).toNat)) h2

/-- Formal summability and pointwise `Summable` criterion for continuous homogeneous operator
families (`lem:somfam`, repaired with `Continuous (D j)`). -/
theorem lem_somfam {J : Type*} {ν : ℕ} (D : J → FormalOp ν) (n : J → Fin ν → ℤ)
    (hHom : ∀ j, IsMultiHomogeneous (D j) (n j)) (hCont : ∀ j, Continuous (D j))
    (hNonneg : ∀ j, 0 ≤ vecSum (n j))
    (hFin : ∀ k : ℕ, Set.Finite { j : J | vecSum (n j) = (k : ℤ) })
    (φ : FormalSeries ν) :
    (∀ e : Fin ν →₀ ℕ, Set.Finite { j : J | MvPowerSeries.coeff e (D j φ) ≠ 0 }) ∧
    (∀ k : ℕ, Set.Finite { j : J | (D j φ).order ≤ (k : ℕ∞) }) ∧
    Summable (fun j ↦ D j φ) := by
  have hcoeff : ∀ e : Fin ν →₀ ℕ,
      Set.Finite { j : J | MvPowerSeries.coeff e (D j φ) ≠ 0 } := fun e ↦
    (somfam_finite_vecSum_le hNonneg hFin e.degree).subset fun j hj ↦ by
      rw [Set.mem_ofPred_eq] at hj ⊢
      by_contra hlt; push Not at hlt
      exact hj (somfam_coeff_eq_zero_of_lt (hHom j) (hCont j) (hNonneg j) φ hlt)
  have hord : ∀ k : ℕ, Set.Finite { j : J | (D j φ).order ≤ (k : ℕ∞) } := fun k ↦
    (somfam_finite_vecSum_le hNonneg hFin k).subset fun j hj ↦ by
      rw [Set.mem_ofPred_eq] at hj ⊢
      have hle : ((vecSum (n j)).toNat : ℕ∞) ≤ (k : ℕ∞) :=
        le_trans (le_trans le_add_self
          (le_order_of_continuous_isMultiHomogeneous (hHom j) (hCont j) (hNonneg j) φ)) hj
      have hnat : (vecSum (n j)).toNat ≤ k := Nat.cast_le.mp hle
      have h0 := hNonneg j; omega
  exact ⟨hcoeff, hord, MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun e ↦
    summable_of_hasFiniteSupport (hcoeff e)⟩

/-- Sum operator `φ ↦ ∑' j, D j φ` associated with a summable continuous homogeneous family. -/
noncomputable def somfamOp {J : Type*} {ν : ℕ} (D : J → FormalOp ν) (n : J → Fin ν → ℤ)
    (hHom : ∀ j, IsMultiHomogeneous (D j) (n j)) (hCont : ∀ j, Continuous (D j))
    (hNonneg : ∀ j, 0 ≤ vecSum (n j))
    (hFin : ∀ k : ℕ, Set.Finite { j : J | vecSum (n j) = (k : ℤ) }) :
    FormalOp ν where
  toFun φ := ∑' j : J, D j φ
  map_add' φ ψ := by
    have h1 := (lem_somfam D n hHom hCont hNonneg hFin φ).2.2
    have h2 := (lem_somfam D n hHom hCont hNonneg hFin ψ).2.2
    exact ((h1.hasSum.add h2.hasSum).congr_fun fun j ↦ map_add (D j) φ ψ).tsum_eq
  map_smul' c φ := by
    have h1 := (lem_somfam D n hHom hCont hNonneg hFin φ).2.2
    exact ((h1.hasSum.const_smul c).congr_fun fun j ↦ map_smul (D j) c φ).tsum_eq

@[simp]
theorem somfamOp_apply {J : Type*} {ν : ℕ} (D : J → FormalOp ν) (n : J → Fin ν → ℤ)
    (hHom : ∀ j, IsMultiHomogeneous (D j) (n j)) (hCont : ∀ j, Continuous (D j))
    (hNonneg : ∀ j, 0 ≤ vecSum (n j))
    (hFin : ∀ k : ℕ, Set.Finite { j : J | vecSum (n j) = (k : ℤ) })
    (φ : FormalSeries ν) :
    somfamOp D n hHom hCont hNonneg hFin φ = ∑' j : J, D j φ := by rfl

theorem continuous_somfamOp {J : Type*} {ν : ℕ} (D : J → FormalOp ν) (n : J → Fin ν → ℤ)
    (hHom : ∀ j, IsMultiHomogeneous (D j) (n j)) (hCont : ∀ j, Continuous (D j))
    (hNonneg : ∀ j, 0 ≤ vecSum (n j))
    (hFin : ∀ k : ℕ, Set.Finite { j : J | vecSum (n j) = (k : ℤ) }) :
    Continuous (somfamOp D n hHom hCont hNonneg hFin) := by
  rw [continuous_iff_continuousAt]
  intro φ₀
  rw [ContinuousAt, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  let s : Finset J := (somfam_finite_vecSum_le hNonneg hFin e.degree).toFinset
  have heq : ∀ φ : FormalSeries ν, MvPowerSeries.coeff e
      (somfamOp D n hHom hCont hNonneg hFin φ) =
      ∑ j ∈ s, MvPowerSeries.coeff e (D j φ) := fun φ ↦ by
    have hsum := (lem_somfam D n hHom hCont hNonneg hFin φ).2.2
    have hmap := hsum.hasSum.map (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
      (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
    have hts : (∑' j : J, MvPowerSeries.coeff e (D j φ)) =
        MvPowerSeries.coeff e (∑' j : J, D j φ) := hmap.tsum_eq
    rw [somfamOp_apply, ← hts]
    refine tsum_eq_sum fun j hj ↦ somfam_coeff_eq_zero_of_lt (hHom j) (hCont j) (hNonneg j) φ ?_
    by_contra hle; push Not at hle; exact hj ((Set.Finite.mem_toFinset _).mpr hle)
  simp_rw [heq]
  exact (continuous_finsetSum s fun j _ ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e).comp (hCont j)).continuousAt

/-! ### Eigenvalue operators and componentwise conjugacy (`remNRcN`) -/

/-- Eigenvalue scalar `Δ_q(n) = q^n - 1` for diffeomorphisms (`remNRcN`). -/
noncomputable def diffEigVal {ν : ℕ} (q : Fin ν → ℂ) (n : Fin ν → ℤ) : ℂ := cPowZ q n - 1

theorem diffEigVal_def {ν : ℕ} (q : Fin ν → ℂ) (n : Fin ν → ℤ) :
    diffEigVal q n = cPowZ q n - 1 := by rfl

/-- Non-resonance of `q ∈ (ℂ^*)^ν` is equivalent to `Δ_q(n) ≠ 0` for all `n ∈ 𝒩`
(`eqqnonrescN`). -/
theorem isNonResonantDiff_iff_diffEigVal {ν : ℕ} {q : Fin ν → ℂ} :
    IsNonResonantDiff q ↔ (∀ i, q i ≠ 0) ∧ ∀ n : NIndex ν, diffEigVal q n ≠ 0 := by
  rw [isNonResonantDiff_iff_cPowZ]; simp only [diffEigVal_def, sub_ne_zero]

/-- Difference operator `L_q^{(i)} : φ ↦ q_i⁻¹ φ ∘ R_q - φ` (`remNRcN`). -/
noncomputable def diffEigOp {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (i : Fin ν) :
    FormalOp ν :=
  (q i)⁻¹ • (diagCompOp hq).toLinearMap - LinearMap.id

theorem diffEigOp_def {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (i : Fin ν) :
    diffEigOp hq i = (q i)⁻¹ • (diagCompOp hq).toLinearMap - LinearMap.id := by rfl

@[simp]
theorem diffEigOp_apply {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (i : Fin ν)
    (φ : FormalSeries ν) :
    diffEigOp hq i φ = (q i)⁻¹ • diagCompOp hq φ - φ := by rfl

private lemma diagCompOp_monomial {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0)
    (m : Fin ν →₀ ℕ) :
    diagCompOp hq (MvPowerSeries.monomial m 1) =
      cPowZ q (natToIntVec m) • MvPowerSeries.monomial m (1 : ℂ) := by
  have hsub : MvPowerSeries.HasSubst (diagLinearFamily q) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp [diagLinearFamily_apply]
  have hfam : diagLinearFamily q = fun j ↦ q j • MvPowerSeries.X j :=
    funext fun j ↦ by rw [diagLinearFamily_apply, MvPowerSeries.smul_eq_C_mul]
  rw [diagCompOp_apply, MvPowerSeries.subst_monomial hsub, map_one, one_mul, hfam,
    ← MvPowerSeries.monomial_eq, ← LinearMap.map_smul, smul_eq_mul, mul_one, cPowZ_natToIntVec,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Monomial eigenvalue action of `L_q^{(i)}` on `z^m` (`eqDeqnev`). -/
theorem diffEigOp_monomial {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (i : Fin ν)
    (m : Fin ν →₀ ℕ) :
    diffEigOp hq i (MvPowerSeries.monomial m 1) =
      diffEigVal q (natToIntVec m - basisVec ν i) • MvPowerSeries.monomial m 1 := by
  have hmul : cPowZ q (natToIntVec m - basisVec ν i) * q i = cPowZ q (natToIntVec m) := by
    rw [← cPowZ_basisVec q i, ← cPowZ_add hq, sub_add_cancel]
  have hpow : (q i)⁻¹ * cPowZ q (natToIntVec m) = cPowZ q (natToIntVec m - basisVec ν i) := by
    rw [← hmul, mul_comm _ (q i), ← mul_assoc, inv_mul_cancel₀ (hq i), one_mul]
  rw [diffEigOp_apply, diagCompOp_monomial hq, smul_smul, hpow, diffEigVal_def, sub_smul, one_smul]

/-- Eigenvalue formula `L_q^{(i)} z^{n + e_i} = Δ_q(n) z^{n + e_i}` (`eqDeqnev`). -/
theorem diffEigOp_monomial_shift {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0) (i : Fin ν)
    (n : Fin ν → ℤ) (m : Fin ν →₀ ℕ) (hm : ∀ j, (m j : ℤ) = n j + basisVec ν i j) :
    diffEigOp hq i (MvPowerSeries.monomial m 1) =
      diffEigVal q n • MvPowerSeries.monomial m 1 := by
  have hn : natToIntVec m - basisVec ν i = n := by
    ext j; rw [Pi.sub_apply, natToIntVec_apply, hm j]; ring
  rw [diffEigOp_monomial hq i m, hn]

/-- Eigenvalue scalar `\tilde{Δ}_λ(n) = λ · n` for vector fields (`remNRcN`). -/
def vfEigVal {ν : ℕ} (lam : Fin ν → ℂ) (n : Fin ν → ℤ) : ℂ := cDotZ lam n

theorem vfEigVal_def {ν : ℕ} (lam : Fin ν → ℂ) (n : Fin ν → ℤ) :
    vfEigVal lam n = cDotZ lam n := by rfl

/-- Non-resonance of `λ ∈ ℂ^ν` is equivalent to `\tilde{Δ}_λ(n) ≠ 0` for all `n ∈ 𝒩`
(`eqlanonrescN`). -/
theorem isNonResonantVF_iff_vfEigVal {ν : ℕ} {lam : Fin ν → ℂ} :
    IsNonResonantVF lam ↔ ∀ n : NIndex ν, vfEigVal lam n ≠ 0 := isNonResonantVF_iff_cDotZ

/-- Linear differential operator `\tilde{L}_λ^{(i)} = X_{V_λ} - λ_i id` (`remNRcN`). -/
noncomputable def vfEigOp {ν : ℕ} (lam : Fin ν → ℂ) (i : Fin ν) : FormalOp ν :=
  (linearDiagDeriv lam).toLinearMap - (lam i) • LinearMap.id

theorem vfEigOp_def {ν : ℕ} (lam : Fin ν → ℂ) (i : Fin ν) :
    vfEigOp lam i = (linearDiagDeriv lam).toLinearMap - (lam i) • LinearMap.id := by rfl

@[simp]
theorem vfEigOp_apply {ν : ℕ} (lam : Fin ν → ℂ) (i : Fin ν) (φ : FormalSeries ν) :
    vfEigOp lam i φ = linearDiagDeriv lam φ - lam i • φ := by rfl

private lemma X_mul_pderiv_monomial {ν : ℕ} (j : Fin ν) (m : Fin ν →₀ ℕ) :
    MvPowerSeries.X j * MvPowerSeries.pderiv j (MvPowerSeries.monomial m (1 : ℂ)) =
      (m j : ℂ) • MvPowerSeries.monomial m (1 : ℂ) := by
  classical
  ext e
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, map_smul, smul_eq_mul,
    MvPowerSeries.coeff_monomial]
  by_cases hje : Finsupp.single j 1 ≤ e
  · rw [ite_eq_left hje, one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le hje,
      MvPowerSeries.coeff_monomial]
    by_cases hme : e = m
    · subst hme
      have hpos : 1 ≤ e j := by simpa using hje j
      simp only [↓reduceIte, Finsupp.tsub_apply, Finsupp.single_eq_same, mul_one]
      rw [one_mul]
      exact_mod_cast Nat.sub_add_cancel hpos
    · rw [ite_eq_right hme, zero_mul, mul_zero]
  · rw [ite_eq_right hje]
    have he0 : e j = 0 := by by_contra hne; apply hje; rw [Finsupp.single_le_iff]; omega
    by_cases hme : e = m
    · subst hme; simp [he0]
    · rw [ite_eq_right hme, mul_zero]

/-- Monomial eigenvalue action of `\tilde{L}_λ^{(i)}` on `z^m` (`eqDelanev`). -/
theorem vfEigOp_monomial {ν : ℕ} (lam : Fin ν → ℂ) (i : Fin ν) (m : Fin ν →₀ ℕ) :
    vfEigOp lam i (MvPowerSeries.monomial m 1) =
      vfEigVal lam (natToIntVec m - basisVec ν i) • MvPowerSeries.monomial m 1 := by
  have hL : linearDiagDeriv lam (MvPowerSeries.monomial m 1) =
      cDotZ lam (natToIntVec m) • MvPowerSeries.monomial m (1 : ℂ) := by
    rw [linearDiagDeriv_apply]
    simp_rw [mul_assoc, X_mul_pderiv_monomial, mul_smul_comm, ← MvPowerSeries.smul_eq_C_mul,
      smul_smul]
    rw [← Finset.sum_smul, cDotZ_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hsub : cDotZ lam (natToIntVec m - basisVec ν i) = cDotZ lam (natToIntVec m) - lam i := by
    simp only [cDotZ_def, Pi.sub_apply, natToIntVec_apply, basisVec_apply, Int.cast_sub,
      Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_natCast, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [vfEigOp_apply, hL, ← sub_smul, ← hsub, vfEigVal_def]

/-- Eigenvalue formula `\tilde{L}_λ^{(i)} z^{n + e_i} = \tilde{Δ}_λ(n) z^{n + e_i}`
(`eqDelanev`). -/
theorem vfEigOp_monomial_shift {ν : ℕ} (lam : Fin ν → ℂ) (i : Fin ν) (n : Fin ν → ℤ)
    (m : Fin ν →₀ ℕ) (hm : ∀ j, (m j : ℤ) = n j + basisVec ν i j) :
    vfEigOp lam i (MvPowerSeries.monomial m 1) =
      vfEigVal lam n • MvPowerSeries.monomial m 1 := by
  have hn : natToIntVec m - basisVec ν i = n := by
    ext j; rw [Pi.sub_apply, natToIntVec_apply, hm j]; ring
  rw [vfEigOp_monomial lam i m, hn]

/-- Componentwise equivalence (`eqqconji`) between the diffeomorphism conjugacy equation
`R_q ∘ (id + a) ∘ h = h ∘ R_q` and `L_q^{(i)} h_i = a_i ∘ h` (`remNRcN`). -/
theorem diffEigOp_conj_iff {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0)
    (a : NonlinPart ν) (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    diagCoordAuto hq * a.toCoordAuto * h = h * diagCoordAuto hq ↔
      ∀ i : Fin ν, diffEigOp hq i (h i) = compAlgHom h h.constantCoeff_apply (a i) := by
  rw [MvPowerSeries.CoordAuto.coe_ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hlhs : (diagCoordAuto hq * a.toCoordAuto * h) i =
      q i • (h i + compAlgHom h h.constantCoeff_apply (a i)) := by
    have hh := MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_apply
    have hah := MvPowerSeries.hasSubst_of_constantCoeff_zero
      (a.toCoordAuto * h).constantCoeff_apply
    rw [mul_assoc, MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply,
      diagCoordAuto_apply, MvPowerSeries.subst_mul hah, MvPowerSeries.subst_C,
      MvPowerSeries.subst_X hah, ← MvPowerSeries.smul_eq_C_mul, MvPowerSeries.CoordAuto.coe_mul,
      MvPowerSeries.substComp_apply, NonlinPart.toCoordAuto_apply, MvPowerSeries.subst_add hh,
      MvPowerSeries.subst_X hh, compAlgHom_apply]
  have hrhs : (h * diagCoordAuto hq) i = diagCompOp hq (h i) := by
    rw [MvPowerSeries.CoordAuto.coe_mul, MvPowerSeries.substComp_apply, diagCompOp_apply]
    congr 1; funext j; rw [diagCoordAuto_apply, diagLinearFamily_apply]
  rw [hlhs, hrhs, diffEigOp_apply, sub_eq_iff_eq_add']
  constructor
  · intro heq
    have hsm := congrArg (fun x : FormalSeries ν ↦ (q i)⁻¹ • x) heq.symm
    simpa [smul_smul, inv_mul_cancel₀ (hq i)] using hsm
  · intro heq
    have hsm := congrArg (fun x : FormalSeries ν ↦ q i • x) heq.symm
    simpa [smul_smul, mul_inv_cancel₀ (hq i)] using hsm

/-- Operator-conjugacy equivalence combining `eq:linqoperator` and `eqqconji`. -/
theorem diffEigOp_conj_op_iff {ν : ℕ} {q : Fin ν → ℂ} (hq : ∀ i, q i ≠ 0)
    (a : NonlinPart ν) (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    (diagCompOp hq).toLinearMap ∘ₗ
        (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ
        (diagCompOp hq).symm.toLinearMap =
      (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ
        (compAlgHom a.toCoordAuto a.toCoordAuto.constantCoeff_apply).toLinearMap ↔
      ∀ i : Fin ν, diffEigOp hq i (h i) = compAlgHom h h.constantCoeff_apply (a i) :=
  (prop_linoperators_diff hq a h).symm.trans (diffEigOp_conj_iff hq a h)

/-- Componentwise equivalence (`eqlaconji`) between the vector field conjugacy equation
`L_λ(h_i) = C_h(λ_i z_i + a_i)` and `\tilde{L}_λ^{(i)} h_i = a_i ∘ h` (`remNRcN`). -/
theorem vfEigOp_conj_iff {ν : ℕ} (lam : Fin ν → ℂ) (a : NonlinPart ν)
    (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    (∀ i : Fin ν,
      linearDiagDeriv lam (h i) =
        compAlgHom h h.constantCoeff_apply (diagLinearFamily lam i + a i)) ↔
      ∀ i : Fin ν, vfEigOp lam i (h i) = compAlgHom h h.constantCoeff_apply (a i) := by
  refine forall_congr' fun i ↦ ?_
  have hrhs : compAlgHom h h.constantCoeff_apply (diagLinearFamily lam i + a i) =
      lam i • h i + compAlgHom h h.constantCoeff_apply (a i) := by
    rw [map_add, diagLinearFamily_apply, ← MvPowerSeries.smul_eq_C_mul, map_smul, compAlgHom_apply,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_apply)]
  rw [hrhs, vfEigOp_apply, sub_eq_iff_eq_add']

/-- Operator-commutator equivalence combining `eq:linloperator` and `eqlaconji`. -/
theorem vfEigOp_conj_commutator_iff {ν : ℕ} (lam : Fin ν → ℂ) (a : NonlinPart ν)
    (h : MvPowerSeries.CoordAuto (Fin ν) ℂ) :
    (linearDiagDeriv lam).toLinearMap ∘ₗ (compAlgHom h h.constantCoeff_apply).toLinearMap -
        (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ (linearDiagDeriv lam).toLinearMap =
      (compAlgHom h h.constantCoeff_apply).toLinearMap ∘ₗ (derivOp a).toLinearMap ↔
      ∀ i : Fin ν, vfEigOp lam i (h i) = compAlgHom h h.constantCoeff_apply (a i) :=
  (prop_linoperators_vf lam a h).trans (vfEigOp_conj_iff lam a h)

/-! ### Properties of the coarmould `D_•(a)` (`lemdefDbulf`) -/

theorem continuous_pderiv {ν : ℕ} (i : Fin ν) :
    Continuous (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) i) := by
  rw [continuous_iff_continuousAt]
  intro φ₀
  rw [ContinuousAt, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp_rw [MvPowerSeries.coeff_pderiv]
  exact ((MvPowerSeries.WithPiTopology.continuous_coeff ℂ _).mul continuous_const).continuousAt

private lemma continuous_orderedForestOp {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν) (l : List (NTree ν)) :
    Continuous (NForest.orderedForestOp op l) := by
  induction l with
  | nil => rw [NForest.orderedForestOp_nil]; exact continuous_id
  | cons U rest ih =>
    have hfun : (NForest.orderedForestOp op (U :: rest) : FormalSeries ν → FormalSeries ν) =
        fun φ ↦ ∑ i : Fin ν,
          op U (MvPowerSeries.X i) * NForest.orderedForestOp op rest (MvPowerSeries.pderiv i φ) :=
      funext fun φ ↦ by simp [NForest.orderedForestOp_cons]
    rw [hfun]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (ih.comp (continuous_pderiv i))

/-- Every coarmould operator `coarmould a F` is continuous in `MvPowerSeries.WithPiTopology`. -/
theorem coarmould_continuous {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) :
    Continuous (NForest.coarmould a F) := by
  rw [NForest.coarmould_def]; exact (continuous_orderedForestOp _ _).const_smul _

/-- Two continuous `ℂ`-linear operators agreeing on all monomials are equal. -/
theorem formalOp_ext_monomial {ν : ℕ} {T₁ T₂ : FormalOp ν}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (hm : ∀ m : Fin ν →₀ ℕ, T₁ (MvPowerSeries.monomial m 1) = T₂ (MvPowerSeries.monomial m 1)) :
    T₁ = T₂ := by
  ext1 φ
  refine MvPowerSeries.ext fun e ↦ ?_
  have hhas : ∀ T : FormalOp ν, Continuous T →
      HasSum (fun m : Fin ν →₀ ℕ ↦
        MvPowerSeries.coeff e (T (MvPowerSeries.monomial m (MvPowerSeries.coeff m φ))))
        (MvPowerSeries.coeff e (T φ)) := fun T hTc ↦
    ((MvPowerSeries.WithPiTopology.hasSum_of_monomials_self φ).map T.toAddMonoidHom hTc).map
      (MvPowerSeries.coeff (R := ℂ) e).toAddMonoidHom
      (MvPowerSeries.WithPiTopology.continuous_coeff ℂ e)
  have heq : ∀ m : Fin ν →₀ ℕ,
      MvPowerSeries.coeff e (T₁ (MvPowerSeries.monomial m (MvPowerSeries.coeff m φ))) =
        MvPowerSeries.coeff e (T₂ (MvPowerSeries.monomial m (MvPowerSeries.coeff m φ))) := by
    intro m
    have hsm : MvPowerSeries.monomial m (MvPowerSeries.coeff m φ) =
        MvPowerSeries.coeff m φ • MvPowerSeries.monomial m (1 : ℂ) := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, map_smul, map_smul, hm m]
  have h1 := hhas T₁ h₁
  simp_rw [heq] at h1
  exact h1.unique (hhas T₂ h₂)

/-- The zero operator is multi-homogeneous of every degree `n`. -/
theorem isMultiHomogeneous_zero {ν : ℕ} (n : Fin ν → ℤ) :
    IsMultiHomogeneous (0 : FormalOp ν) n := by
  rw [isMultiHomogeneous_def]; intro m; exact ⟨0, by simp⟩

/-- The identity operator is `0`-homogeneous. -/
theorem isMultiHomogeneous_id {ν : ℕ} :
    IsMultiHomogeneous (LinearMap.id : FormalOp ν) 0 := by
  rw [isMultiHomogeneous_def]
  intro m; refine ⟨1, ?_⟩
  have hnn : isShiftExponentNonneg m (0 : Fin ν → ℤ) := fun i ↦ by simp
  rw [dite_eq_left hnn]
  refine congrArg (fun d ↦ MvPowerSeries.monomial d (1 : ℂ)) (Finsupp.ext fun i ↦ ?_)
  exact Nat.cast_injective (R := ℤ) (by simpa using (shiftExponent_apply_of_nonneg hnn i).symm)

/-- Scalar multiples preserve `IsMultiHomogeneous`. -/
theorem isMultiHomogeneous_smul {ν : ℕ} (c : ℂ) {D : FormalOp ν} {n : Fin ν → ℤ}
    (hD : IsMultiHomogeneous D n) : IsMultiHomogeneous (c • D) n := by
  rw [isMultiHomogeneous_def] at hD ⊢
  intro m; rcases hD m with ⟨c₀, hc₀⟩; refine ⟨c * c₀, ?_⟩
  rw [LinearMap.smul_apply, hc₀]
  split_ifs <;> simp [← LinearMap.map_smul]

/-- Finite sums preserve `IsMultiHomogeneous`. -/
theorem isMultiHomogeneous_sum {ν : ℕ} {ι : Type*} (s : Finset ι)
    (D : ι → FormalOp ν) (n : Fin ν → ℤ) (hD : ∀ i ∈ s, IsMultiHomogeneous (D i) n) :
    IsMultiHomogeneous (∑ i ∈ s, D i) n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isMultiHomogeneous_zero n
  | @insert a s has ih =>
    rw [Finset.sum_insert has, isMultiHomogeneous_def]
    intro m
    rcases (isMultiHomogeneous_def _ _).mp (hD a (Finset.mem_insert_self a s)) m with ⟨c₁, hc₁⟩
    rcases (isMultiHomogeneous_def _ _).mp
      (ih fun i hi ↦ hD i (Finset.mem_insert_of_mem hi)) m with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [LinearMap.add_apply, hc₁, hc₂]
    split_ifs <;> simp [map_add]

private lemma isShiftExponentNonneg_shiftExponent {ν : ℕ} {m : Fin ν →₀ ℕ} {n₁ n₂ : Fin ν → ℤ}
    (h₂ : isShiftExponentNonneg m n₂) :
    isShiftExponentNonneg (shiftExponent m n₂) n₁ ↔ isShiftExponentNonneg m (n₁ + n₂) := by
  refine forall_congr' fun i ↦ ?_
  change (0 ≤ (shiftExponent m n₂ i : ℤ) + n₁ i) ↔ (0 ≤ (m i : ℤ) + (n₁ i + n₂ i))
  rw [shiftExponent_apply_of_nonneg h₂ i]; omega

/-- Composition of an `n₁`-homogeneous and an `n₂`-homogeneous operator is
`(n₁ + n₂)`-homogeneous. -/
theorem isMultiHomogeneous_comp {ν : ℕ} {D₁ D₂ : FormalOp ν} {n₁ n₂ : Fin ν → ℤ}
    (h₁ : IsMultiHomogeneous D₁ n₁) (h₂ : IsMultiHomogeneous D₂ n₂) :
    IsMultiHomogeneous (D₁ ∘ₗ D₂) (n₁ + n₂) := by
  rw [isMultiHomogeneous_def] at h₁ h₂ ⊢
  intro m; rcases h₂ m with ⟨c₂, hc₂⟩
  by_cases hsh₂ : isShiftExponentNonneg m n₂
  · rw [dite_eq_left hsh₂] at hc₂
    rcases h₁ (shiftExponent m n₂) with ⟨c₁, hc₁⟩
    refine ⟨c₂ * c₁, ?_⟩
    have hm2 : MvPowerSeries.monomial (shiftExponent m n₂) c₂ =
        c₂ • MvPowerSeries.monomial (shiftExponent m n₂) 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [LinearMap.comp_apply, hc₂, hm2, map_smul, hc₁]
    by_cases hsh₁ : isShiftExponentNonneg (shiftExponent m n₂) n₁
    · have hsh12 := (isShiftExponentNonneg_shiftExponent hsh₂).mp hsh₁
      rw [dite_eq_left hsh₁, dite_eq_left hsh12, ← LinearMap.map_smul, smul_eq_mul]
      congr 2; ext i; apply Nat.cast_injective (R := ℤ)
      rw [shiftExponent_apply_of_nonneg hsh₁ i, shiftExponent_apply_of_nonneg hsh₂ i,
        shiftExponent_apply_of_nonneg hsh12 i, Pi.add_apply]; omega
    · rw [dite_eq_right hsh₁,
        dite_eq_right ((isShiftExponentNonneg_shiftExponent hsh₂).not.mp hsh₁), smul_zero]
  · rw [dite_eq_right hsh₂] at hc₂
    refine ⟨0, ?_⟩
    rw [LinearMap.comp_apply, hc₂, map_zero]
    split_ifs <;> simp

/-- Each partial derivative `∂_i` is `(-e_i)`-homogeneous. -/
theorem isMultiHomogeneous_pderiv {ν : ℕ} (i : Fin ν) :
    IsMultiHomogeneous (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) i).toLinearMap
      (-basisVec ν i) := by
  rw [isMultiHomogeneous_def]
  intro m; refine ⟨(m i : ℂ), ?_⟩
  classical
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [Derivation.coeFn_coe, MvPowerSeries.coeff_pderiv]
  by_cases hsh : isShiftExponentNonneg m (-basisVec ν i)
  · rw [dite_eq_left hsh, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
    have hmeq : shiftExponent m (-basisVec ν i) = d ↔ m = d + Finsupp.single i 1 := by
      rw [Finsupp.ext_iff, Finsupp.ext_iff]
      refine forall_congr' fun j ↦ ?_
      have hj := shiftExponent_apply_of_nonneg hsh j
      simp only [Pi.neg_apply, basisVec_apply] at hj
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    split_ifs with h1 h2 h2
    · have hdi : d i + 1 = m i := by simpa using congrArg (fun f : Fin ν →₀ ℕ ↦ f i) h1
      rw [one_mul, ← Nat.cast_one, ← Nat.cast_add, hdi]
    · exact absurd (hmeq.mpr h1.symm) (Ne.symm h2)
    · exact absurd (hmeq.mp h2.symm) (Ne.symm h1)
    · rw [zero_mul]
  · rw [dite_eq_right hsh, MvPowerSeries.coeff_zero, MvPowerSeries.coeff_monomial]
    have hmi0 : m i = 0 := by
      by_contra hne; apply hsh; intro j
      simp only [Pi.neg_apply, basisVec_apply]; split_ifs with hji <;> [subst hji; skip] <;> omega
    have hne : m ≠ d + Finsupp.single i 1 := fun heq ↦ by
      simpa [hmi0] using congrArg (fun f : Fin ν →₀ ℕ ↦ f i) heq
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), zero_mul]

private lemma isMultiHomogeneous_lsmul_of_weight {ν : ℕ} {g : FormalSeries ν}
    {w : Fin ν → ℤ}
    (hg : ∃ c : ℂ, g =
      if _ : ∀ j, 0 ≤ w j then
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm fun j ↦ (w j).toNat) c
      else 0) :
    IsMultiHomogeneous (Algebra.lsmul ℂ ℂ (FormalSeries ν) g) w := by
  rw [isMultiHomogeneous_def]
  rcases hg with ⟨c, rfl⟩
  intro m
  by_cases hw : ∀ j, 0 ≤ w j
  · rw [dite_eq_left hw]
    have hsh : isShiftExponentNonneg m w := fun j ↦ by have := hw j; omega
    refine ⟨c, ?_⟩
    rw [dite_eq_left hsh, Algebra.lsmul_apply, smul_eq_mul, MvPowerSeries.monomial_mul_monomial,
      mul_one]
    congr 2; ext j; apply Nat.cast_injective (R := ℤ)
    rw [Finsupp.add_apply, Nat.cast_add, Finsupp.coe_equivFunOnFinite_symm,
      shiftExponent_apply_of_nonneg hsh j, Int.toNat_of_nonneg (hw j), add_comm]
  · rw [dite_eq_right hw]
    refine ⟨0, ?_⟩
    rw [Algebra.lsmul_apply, smul_eq_mul, zero_mul]
    split_ifs <;> simp

private lemma isMultiHomogeneous_apply_monomial_weight {ν : ℕ} {D : FormalOp ν} {n : Fin ν → ℤ}
    (hD : IsMultiHomogeneous D n) (m : Fin ν →₀ ℕ) (a : ℂ) :
    ∃ c : ℂ, D (MvPowerSeries.monomial m a) =
      if _ : ∀ j, 0 ≤ (natToIntVec m + n) j then
        MvPowerSeries.monomial
          (Finsupp.equivFunOnFinite.symm fun j ↦ ((natToIntVec m + n) j).toNat) c
      else 0 := by
  rcases (isMultiHomogeneous_def _ _).mp hD m with ⟨c, hc⟩
  have hsm : MvPowerSeries.monomial m a = a • MvPowerSeries.monomial m 1 := by
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  rw [hsm, map_smul, hc]
  refine ⟨a * c, ?_⟩
  have heqv : isShiftExponentNonneg m n ↔ ∀ j, 0 ≤ (natToIntVec m + n) j := by
    refine forall_congr' fun j ↦ ?_; simp [natToIntVec_apply]
  split_ifs with h1 h2 h2
  · rw [← LinearMap.map_smul, smul_eq_mul]; congr 2
  · exact absurd (heqv.mp h1) h2
  · exact absurd (heqv.mpr h2) h1
  · rw [smul_zero]

private lemma forest_ofList_cons {ν : ℕ} (T : NTree ν) (rest : List (NTree ν)) :
    (⟨Multiset.ofList (T :: rest)⟩ : NForest ν) =
      NForest.singleton T * ⟨Multiset.ofList rest⟩ := by
  ext1; rw [NForest.trees_mul, NForest.trees_singleton]; rfl

private lemma forest_ofList_nil {ν : ℕ} :
    (⟨Multiset.ofList ([] : List (NTree ν))⟩ : NForest ν) = 1 := by
  ext1; exact (NForest.trees_one ν).symm

/-- Sum of tree weights along `F.sortedTrees` equals `F.weight`. -/
theorem sum_map_weight_sortedTrees {ν : ℕ} (F : NForest ν) :
    (F.sortedTrees.map NTree.weight).sum = F.weight := by
  have hlist : ∀ l : List (NTree ν),
      (l.map NTree.weight).sum = (⟨Multiset.ofList l⟩ : NForest ν).weight := by
    intro l
    induction l with
    | nil => rw [forest_ofList_nil, NForest.weight_one, List.map_nil, List.sum_nil]
    | cons T rest ih =>
      rw [forest_ofList_cons, NForest.weight_mul, NForest.weight_singleton, List.map_cons,
        List.sum_cons, ih]
  rw [hlist]; congr 1; ext1; exact F.multiset_sortedTrees

/-- Length of `F.sortedTrees` equals `F.deg`. -/
theorem length_sortedTrees_eq_deg {ν : ℕ} (F : NForest ν) :
    F.sortedTrees.length = F.deg := by
  have hlist : ∀ l : List (NTree ν), l.length = (⟨Multiset.ofList l⟩ : NForest ν).deg := by
    intro l
    induction l with
    | nil => rw [forest_ofList_nil, NForest.deg_one, List.length_nil]
    | cons T rest ih =>
      rw [forest_ofList_cons, NForest.deg_mul, NForest.deg_singleton, List.length_cons, ih]; omega
  rw [hlist]; congr 1; ext1; exact F.multiset_sortedTrees

private lemma coarmould_and_tree_isMultiHomogeneous {ν : ℕ} (a : NonlinPart ν) :
    ∀ k : ℕ, ∀ F : NForest ν, F.size ≤ k → IsMultiHomogeneous (NForest.coarmould a F) F.weight := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F hF
    have htree : ∀ T : NTree ν, T.size ≤ F.size →
        IsMultiHomogeneous (NForest.coarmouldTree a T) T.weight := by
      intro T hT
      have hC := ih T.children.size (lt_of_lt_of_le (NForest.size_children_lt T) (hT.trans hF))
        T.children le_rfl
      rw [NForest.coarmouldTree_eq]
      refine isMultiHomogeneous_sum Finset.univ _ T.weight fun i _ ↦ ?_
      have hroot : T.weight = (T.rootLabel : Fin ν → ℤ) + T.children.weight := by
        conv_lhs => rw [← T.attach_rootLabel_children]
        rw [NForest.weight_attach]
      have hterm : IsMultiHomogeneous
          (Algebra.lsmul ℂ ℂ (FormalSeries ν) (NForest.coarmould a T.children
            (a.aCoeff i T.rootLabel • MvPowerSeries.monomial (T.rootLabel.shiftNat i) 1)))
          (T.weight + basisVec ν i) := by
        by_cases hnn : T.rootLabel.isShiftNonneg i
        · have hsm : a.aCoeff i T.rootLabel • MvPowerSeries.monomial (T.rootLabel.shiftNat i) 1 =
              MvPowerSeries.monomial (T.rootLabel.shiftNat i) (a.aCoeff i T.rootLabel) := by
            rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
          have hw : natToIntVec (T.rootLabel.shiftNat i) + T.children.weight =
              T.weight + basisVec ν i := by
            ext j; rw [Pi.add_apply, natToIntVec_apply, NIndex.shiftNat_apply_of_nonneg hnn, hroot]
            change T.rootLabel j + basisVec ν i j + T.children.weight j =
              T.rootLabel j + T.children.weight j + basisVec ν i j; ring
          have happ := isMultiHomogeneous_apply_monomial_weight hC
            (T.rootLabel.shiftNat i) (a.aCoeff i T.rootLabel)
          rw [hsm]; rw [hw] at happ
          exact isMultiHomogeneous_lsmul_of_weight happ
        · rw [NonlinPart.aCoeff_eq_zero_of_not_nonneg _ _ _ hnn, zero_smul, map_zero]
          have halg : Algebra.lsmul ℂ ℂ (FormalSeries ν) (0 : FormalSeries ν) = 0 := by
            ext φ; simp
          rw [halg]; exact isMultiHomogeneous_zero _
      simpa [add_assoc] using isMultiHomogeneous_comp hterm (isMultiHomogeneous_pderiv i)
    rw [NForest.coarmould_def]
    refine isMultiHomogeneous_smul _ ?_
    have hlist : ∀ l : List (NTree ν), (∀ T ∈ l, T.size ≤ F.size) →
        IsMultiHomogeneous (NForest.orderedForestOp (fun T φ ↦ NForest.coarmouldTree a T φ) l)
          (l.map NTree.weight).sum := by
      intro l hl
      induction l with
      | nil => simpa using isMultiHomogeneous_id
      | cons U rest ihrest =>
        rw [NForest.orderedForestOp_cons, List.map_cons, List.sum_cons]
        refine isMultiHomogeneous_sum Finset.univ _ _ fun i _ ↦ ?_
        have hUX := isMultiHomogeneous_apply_monomial_weight
          (htree U (hl U List.mem_cons_self)) (Finsupp.single i 1) 1
        have hwU : natToIntVec (Finsupp.single i 1) + U.weight = U.weight + basisVec ν i := by
          ext j; simp [basisVec_apply, Finsupp.single_apply, eq_comm, add_comm]
        rw [hwU] at hUX
        have hlsmul : IsMultiHomogeneous
            (Algebra.lsmul ℂ ℂ (FormalSeries ν) (NForest.coarmouldTree a U (MvPowerSeries.X i)))
            (U.weight + basisVec ν i) := by
          rw [MvPowerSeries.X_def i]; exact isMultiHomogeneous_lsmul_of_weight hUX
        have hcomp := isMultiHomogeneous_comp hlsmul
          (isMultiHomogeneous_comp (ihrest fun T hT ↦ hl T (List.mem_cons_of_mem _ hT))
            (isMultiHomogeneous_pderiv i))
        have hw : (U.weight + basisVec ν i) + ((rest.map NTree.weight).sum + -basisVec ν i) =
            U.weight + (rest.map NTree.weight).sum := by ext j; simp; ring
        rwa [hw] at hcomp
    rw [← sum_map_weight_sortedTrees F]
    exact hlist F.sortedTrees fun T hT ↦ NForest.size_mem_le (F.mem_sortedTrees_iff.mp hT)

/-- Each coarmould operator `coarmould a F` is multi-homogeneous of degree `F.weight`
(`lemdefDbulf`). -/
theorem coarmould_isMultiHomogeneous {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) :
    IsMultiHomogeneous (NForest.coarmould a F) F.weight :=
  coarmould_and_tree_isMultiHomogeneous a F.size F le_rfl

/-- Each tree coarmould operator `coarmouldTree a T` is multi-homogeneous of degree `T.weight`
(`lemdefDbulf`). -/
theorem coarmouldTree_isMultiHomogeneous {ν : ℕ} (a : NonlinPart ν) (T : NTree ν) :
    IsMultiHomogeneous (NForest.coarmouldTree a T) T.weight := by
  simpa [NForest.coarmould_singleton] using coarmould_isMultiHomogeneous a (NForest.singleton T)

/-- Total-order lower bound `ord(D_F(a) φ) ≥ ord φ + |‖F‖|` (`lemdefDbulf`). -/
theorem coarmould_order_ge {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) (φ : FormalSeries ν) :
    φ.order + (F.absWeight : ℕ∞) ≤ (NForest.coarmould a F φ).order := by
  have h := le_order_of_continuous_isMultiHomogeneous (coarmould_isMultiHomogeneous a F)
    (coarmould_continuous a F) F.vecSum_weight_nonneg φ
  rwa [← F.natCast_absWeight, Int.toNat_natCast] at h

/-- Uniqueness of the coarmould `D_•(a)` characterized by (i) `D 1 = id`, (ii) the grafting
recurrence on `singleton (attach n F)`, and (iii) the forest expansion (`lemdefDbulf`). -/
theorem coarmould_uniqueness {ν : ℕ} (a : NonlinPart ν) (D : NForest ν → FormalOp ν)
    (h1 : D 1 = LinearMap.id)
    (h2 : ∀ (n : NIndex ν) (F : NForest ν),
      D (NForest.singleton (NTree.attach n F)) =
        ∑ i : Fin ν,
          (Algebra.lsmul ℂ ℂ (FormalSeries ν)
            (D F (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1))) ∘ₗ
            (MvPowerSeries.pderiv i).toLinearMap)
    (h3 : ∀ F : NForest ν, F ≠ 1 →
      D F = ((F.multFactor : ℂ)⁻¹) •
        NForest.orderedForestOp (fun T φ ↦ D (NForest.singleton T) φ) F.sortedTrees) :
    D = NForest.coarmould a := by
  have hstrong : ∀ k : ℕ, ∀ F : NForest ν, F.size ≤ k → D F = NForest.coarmould a F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F hFk
      by_cases hF1 : F = 1
      · subst hF1; rw [h1, NForest.coarmould_one]
      · have hT : ∀ T ∈ F.sortedTrees, D (NForest.singleton T) = NForest.coarmouldTree a T := by
          intro T hTmem
          have hclt := lt_of_lt_of_le (NForest.size_children_lt T)
            ((NForest.size_mem_le (F.mem_sortedTrees_iff.mp hTmem)).trans hFk)
          conv_lhs => rw [← T.attach_rootLabel_children]
          rw [h2 T.rootLabel T.children, ih T.children.size hclt T.children le_rfl,
            ← NForest.coarmould_attach, T.attach_rootLabel_children, NForest.coarmould_singleton]
        rw [h3 F hF1, NForest.coarmould_def]
        congr 1
        have hlist : ∀ l : List (NTree ν),
            (∀ T ∈ l, D (NForest.singleton T) = NForest.coarmouldTree a T) →
            NForest.orderedForestOp (fun T φ ↦ D (NForest.singleton T) φ) l =
              NForest.orderedForestOp (fun T φ ↦ NForest.coarmouldTree a T φ) l := by
          intro l hl
          induction l with
          | nil => rw [NForest.orderedForestOp_nil, NForest.orderedForestOp_nil]
          | cons U rest ihrest =>
            simp only [NForest.orderedForestOp_cons]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [hl U List.mem_cons_self, ihrest fun T hTm ↦ hl T (List.mem_cons_of_mem _ hTm)]
        rw [hlist F.sortedTrees hT]
  exact funext fun F ↦ hstrong F.size F le_rfl

private lemma orderedForestOp_one_eq_zero_of_ne_nil {ν : ℕ}
    (op : NTree ν → FormalSeries ν → FormalSeries ν) {l : List (NTree ν)} (hl : l ≠ []) :
    NForest.orderedForestOp op l 1 = 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons U rest => simp [NForest.orderedForestOp_cons]

/-- For every nonempty forest `F ≠ 1`, `coarmould a F 1 = 0`. -/
theorem coarmould_one_eq_zero_of_ne_one {ν : ℕ} (a : NonlinPart ν) {F : NForest ν}
    (hF : F ≠ 1) : NForest.coarmould a F 1 = 0 := by
  rw [NForest.coarmould_def, LinearMap.smul_apply, orderedForestOp_one_eq_zero_of_ne_nil, smul_zero]
  intro hnil; apply hF; ext1; rw [← F.multiset_sortedTrees, hnil]; rfl

/-- For any forest `F` with `2 ≤ F.deg`, `coarmould a F (X i) = 0` (`L2583`). -/
theorem coarmould_X_eq_zero_of_two_le_deg {ν : ℕ} (a : NonlinPart ν) {F : NForest ν}
    (hF : 2 ≤ F.deg) (i : Fin ν) : NForest.coarmould a F (MvPowerSeries.X i) = 0 := by
  have hlen : 2 ≤ F.sortedTrees.length := (length_sortedTrees_eq_deg F).symm ▸ hF
  rcases hlist : F.sortedTrees with _ | ⟨U₁, _ | ⟨U₂, rest⟩⟩
  · simp [hlist] at hlen
  · simp [hlist] at hlen
  · rw [NForest.coarmould_def, hlist, LinearMap.smul_apply, NForest.orderedForestOp_cons,
      LinearMap.sum_apply]
    have hsum0 : ∑ j : Fin ν,
        ((Algebra.lsmul ℂ ℂ (FormalSeries ν) (NForest.coarmouldTree a U₁ (MvPowerSeries.X j))) ∘ₗ
          (NForest.orderedForestOp (fun T φ ↦ NForest.coarmouldTree a T φ) (U₂ :: rest) ∘ₗ
            (MvPowerSeries.pderiv j).toLinearMap)) (MvPowerSeries.X i) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, Derivation.coeFn_coe]
      classical
      rw [MvPowerSeries.pderiv_X, Pi.single_apply]
      split_ifs
      · rw [orderedForestOp_one_eq_zero_of_ne_nil _ (List.cons_ne_nil U₂ rest), mul_zero]
      · rw [map_zero, mul_zero]
    rw [hsum0, smul_zero]

/-- Explicit action of a single-vertex bamboo coarmould on a coordinate (`L2650`). -/
theorem coarmould_bamboo_one_X {ν : ℕ} (a : NonlinPart ν) (n : NIndex ν) (i : Fin ν) :
    NForest.coarmould a (NForest.singleton (NTree.bambooTree n [])) (MvPowerSeries.X i) =
      a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1 := by
  rw [NTree.bambooTree_nil, NForest.coarmould_attach, LinearMap.sum_apply]
  classical
  simp only [LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul, Derivation.coeFn_coe,
    NForest.coarmould_one, LinearMap.id_apply, MvPowerSeries.pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end

end Papers.arxiv_2507_13216
