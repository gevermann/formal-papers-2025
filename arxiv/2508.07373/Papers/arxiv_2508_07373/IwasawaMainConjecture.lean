module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import Papers.arxiv_2508_07373.PicardTowerLimit

import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# The Iwasawa Main Conjecture and Algebraic Invariants for Branched $\mathbb{Z}_p$-Towers

Formalizes the Iwasawa main conjecture and algebraic $\mu$- and $\lambda$-invariant formulas of
§6.4 (`\label{section:revi}`, lines 2050–2081) of Gambheera and Vallières (`arXiv:2508.07373v1`)
under standard Lean axioms on `TauCeti.SerreGraph` and `TauCeti.Iwasawa`:

1. **Projective-limit exact sequence**: Assembles the levelwise identifications
   $\mathrm{Pic}^0(X_n)[p^\infty] \simeq_{\mathbb{Z}_p} \ker(\mathrm{deg}_{\mathbb{Z}_p})$ into
   the exact sequence $0 \to \mathrm{Pic}^0_\Lambda \to \mathrm{Pic}_{\mathbb{Z}_p, \Lambda} \to
   \mathbb{Z}_p\llbracket X \rrbracket / (X) \to 0$.
2. **Square free resolution of $\mathrm{Pic}_{\mathbb{Z}_p, \Lambda}$**: Uses
   `iwasawaCoordinateEquiv` on unramified fibers, stabilization at level $k_v$ on ramified fibers,
   and $p$-adic compactness of $C_0(X_n; \mathbb{Z}_p)$ to build a square finite free resolution of
   $\mathrm{Pic}_{\mathbb{Z}_p, \Lambda}$ over $\mathbb{Z}_p\llbracket X \rrbracket$ with relation
   determinant $g(X) \cdot \prod_{v \in V^{\mathrm{ram}}} ((1 + X)^{p^{k_v}} - 1) \neq 0$.
3. **Characteristic ideal and algebraic $(\mu, \lambda)$-invariants**: Proves Theorem 6.15
   (`main_conjecture`, `main_conjecture_single`) and Equation `(6.12)` (`mu_Pic0Lambda_eq`,
   `mu_Pic0Lambda_coe_eq`, `lambda_algebraic`, `lambda_algebraic_by_level`).

## Main declarations

- `ChainZpLambda`, `PicZpLambda`, `chainToPicZpLambda`, `pic0LambdaToPicZpLambda`,
  `degPicZpLambda`: projective-limit chain and Picard $\mathbb{Z}_p\llbracket X \rrbracket$-modules
  and the fundamental short exact sequence.
- `module_finite_Pic0Lambda`, `isTorsion_Pic0Lambda`: finite generation and torsion for
  $\mathrm{Pic}^0_\Lambda$ over $\mathbb{Z}_p\llbracket X \rrbracket$.
- `main_conjecture`, `main_conjecture_single`: characteristic-ideal factorization of
  $\mathrm{Pic}^0_\Lambda$.
- `mu_Pic0Lambda_eq`, `mu_Pic0Lambda_coe_eq`, `lambda_algebraic`,
  `ZpVoltageTower.ramifiedLevelFinset`, `lambda_algebraic_by_level`: algebraic $\mu$- and
  $\lambda$-invariant formulas for $\mathrm{Pic}^0_\Lambda$.

## Source correspondence

- §6.4, Theorem 6.15:
  `module_finite_Pic0Lambda`, `isTorsion_Pic0Lambda`, `main_conjecture`, `main_conjecture_single`.
- §6.4, Equation `(6.12)`:
  `mu_Pic0Lambda_eq`, `mu_Pic0Lambda_coe_eq`, `lambda_algebraic`,
  `ZpVoltageTower.ramifiedLevelFinset`, `ZpVoltageTower.mem_ramifiedLevelFinset`,
  `lambda_algebraic_by_level`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset TauCeti TauCeti.SerreGraph

/-! ### §1. Projective-Limit Carriers and Fundamental Short Exact Sequence -/

section ProjectiveLimitCarriers

private abbrev baseV {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)
    (n : ℕ) (v : X.V) : (T.levelGraph n).V := ⟨v, 1⟩

private abbrev mkV {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)
    (n : ℕ) (v : X.V) (σ : levelGroup p n) : (T.levelGraph n).V := ⟨v, QuotientGroup.mk σ⟩

private lemma levelTransitionCover_mapV_base {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) {n m : ℕ} (hnm : n ≤ m) (w : (T.levelGraph m).V) :
    ((T.levelTransitionCover hnm).mapV w).base = w.base := by
  rcases w with ⟨v, c⟩
  induction c using Quotient.inductionOn' with
  | h σ => exact congrArg VoltageVertex.base (T.levelTransitionCover_mapV_mk hnm v σ)

/-- Projective limit $\varprojlim_{n \ge 0} C_0(X_n; \mathbb{Z}_p)$ of $\mathbb{Z}_p$-valued
$0$-chains along transition pushforwards. -/
@[ext]
structure ChainZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X) where
  /-- Level-$n$ chain coordinate in $C_0(X_n; \mathbb{Z}_p)$. -/
  val : ∀ n : ℕ, Chain0 ℤ_[p] (T.levelGraph n)
  /-- Compatibility under `pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm)` for $n \le m$. -/
  compat : ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
    pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm) (val m) = val n

/-- Additive commutative group structure on `ChainZpLambda T`. -/
scoped instance instAddCommGroupChainZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) : AddCommGroup (ChainZpLambda T) :=
  @Function.Injective.addCommGroup _ _
    ⟨fun x y ↦ ⟨fun n ↦ x.val n + y.val n, fun _ _ h ↦ by rw [map_add, x.compat h, y.compat h]⟩⟩
    ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ map_zero _⟩⟩
    ⟨fun k x ↦ ⟨fun n ↦ k • x.val n, fun _ _ h ↦ by rw [map_nsmul, x.compat h]⟩⟩
    ⟨fun x ↦ ⟨fun n ↦ -x.val n, fun _ _ h ↦ by rw [map_neg, x.compat h]⟩⟩
    ⟨fun x y ↦ ⟨fun n ↦ x.val n - y.val n, fun _ _ h ↦ by rw [map_sub, x.compat h, y.compat h]⟩⟩
    ⟨fun k x ↦ ⟨fun n ↦ k • x.val n, fun _ _ h ↦ by rw [map_zsmul, x.compat h]⟩⟩
    _ ChainZpLambda.val (fun _ _ ↦ ChainZpLambda.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Iwasawa algebra `ℤ_p⟦X⟧`-module structure on `ChainZpLambda T`. -/
scoped instance instModuleIwasawaChainZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) : Module ℤ_[p]⟦X⟧ (ChainZpLambda T) where
  smul F x := ⟨fun n ↦ levelChain0AlgHom T n F (x.val n), fun _ _ hnm ↦ by
    rw [pushforward_levelChain0AlgHom, x.compat hnm]⟩
  one_smul x := ChainZpLambda.ext (funext fun n ↦ by
    change levelChain0AlgHom T n 1 (x.val n) = x.val n; rw [map_one]; rfl)
  mul_smul F G x := ChainZpLambda.ext (funext fun n ↦ by
    change levelChain0AlgHom T n (F * G) (x.val n) = _; rw [map_mul]; rfl)
  smul_zero F := ChainZpLambda.ext (funext fun n ↦ map_zero (levelChain0AlgHom T n F))
  smul_add F x y := ChainZpLambda.ext (funext fun n ↦ map_add (levelChain0AlgHom T n F) _ _)
  add_smul F G x := ChainZpLambda.ext (funext fun n ↦ by
    change levelChain0AlgHom T n (F + G) (x.val n) = _; rw [map_add]; rfl)
  zero_smul x := ChainZpLambda.ext (funext fun n ↦ by
    change levelChain0AlgHom T n 0 (x.val n) = 0; rw [map_zero]; rfl)

@[simp] theorem ChainZpLambda.zero_val {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (n : ℕ) : (0 : ChainZpLambda T).val n = 0 := rfl

@[simp] theorem ChainZpLambda.add_val {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (x y : ChainZpLambda T) (n : ℕ) :
    (x + y).val n = x.val n + y.val n := rfl

@[simp] theorem ChainZpLambda.sub_val {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (x y : ChainZpLambda T) (n : ℕ) :
    (x - y).val n = x.val n - y.val n := rfl

@[simp] theorem ChainZpLambda.smul_val {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (F : ℤ_[p]⟦X⟧) (x : ChainZpLambda T) (n : ℕ) :
    (F • x).val n = levelChain0AlgHom T n F (x.val n) := rfl

/-- Projective limit $\varprojlim_{n \ge 0} \mathrm{Pic}_{\mathbb{Z}_p}(X_n)$ of
$\mathbb{Z}_p$-Picard modules along transition pushforwards. -/
@[ext]
structure PicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) where
  /-- Level-$n$ class coordinate in $\mathrm{Pic}_{\mathbb{Z}_p}(X_n)$. -/
  val : ∀ n : ℕ, PicR ℤ_[p] (T.levelGraph n)
  /-- Compatibility under `pushforwardPicR ℤ_[p] (T.levelTransitionCover hnm)` for $n \le m$. -/
  compat : ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
    pushforwardPicR ℤ_[p] (T.levelTransitionCover hnm) (val m) = val n

/-- Additive commutative group structure on `PicZpLambda T`. -/
scoped instance instAddCommGroupPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) : AddCommGroup (PicZpLambda T) :=
  @Function.Injective.addCommGroup _ _
    ⟨fun x y ↦ ⟨fun n ↦ x.val n + y.val n, fun _ _ h ↦ by rw [map_add, x.compat h, y.compat h]⟩⟩
    ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ map_zero _⟩⟩
    ⟨fun k x ↦ ⟨fun n ↦ k • x.val n, fun _ _ h ↦ by rw [map_nsmul, x.compat h]⟩⟩
    ⟨fun x ↦ ⟨fun n ↦ -x.val n, fun _ _ h ↦ by rw [map_neg, x.compat h]⟩⟩
    ⟨fun x y ↦ ⟨fun n ↦ x.val n - y.val n, fun _ _ h ↦ by rw [map_sub, x.compat h, y.compat h]⟩⟩
    ⟨fun k x ↦ ⟨fun n ↦ k • x.val n, fun _ _ h ↦ by rw [map_zsmul, x.compat h]⟩⟩
    (@Pi.addCommGroup ℕ (fun n ↦ PicR ℤ_[p] (T.levelGraph n)) fun _ ↦ inferInstance)
    PicZpLambda.val (fun _ _ ↦ PicZpLambda.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Iwasawa algebra `ℤ_p⟦X⟧`-module structure on `PicZpLambda T`. -/
scoped instance instModuleIwasawaPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) : Module ℤ_[p]⟦X⟧ (PicZpLambda T) where
  smul F x := ⟨fun n ↦ levelPicZpAlgHom T n F (x.val n), fun _ _ hnm ↦ by
    rw [pushforward_levelPicZpAlgHom, x.compat hnm]⟩
  one_smul x := PicZpLambda.ext (funext fun n ↦ by
    change levelPicZpAlgHom T n 1 (x.val n) = x.val n; rw [map_one]; rfl)
  mul_smul F G x := PicZpLambda.ext (funext fun n ↦ by
    change levelPicZpAlgHom T n (F * G) (x.val n) = _; rw [map_mul]; rfl)
  smul_zero F := PicZpLambda.ext (funext fun n ↦ map_zero (levelPicZpAlgHom T n F))
  smul_add F x y := PicZpLambda.ext (funext fun n ↦ map_add (levelPicZpAlgHom T n F) _ _)
  add_smul F G x := PicZpLambda.ext (funext fun n ↦ by
    change levelPicZpAlgHom T n (F + G) (x.val n) = _; rw [map_add]; rfl)
  zero_smul x := PicZpLambda.ext (funext fun n ↦ by
    change levelPicZpAlgHom T n 0 (x.val n) = 0; rw [map_zero]; rfl)

/-- Canonical $\mathbb{Z}_p\llbracket X \rrbracket$-linear quotient map
`ChainZpLambda T →ₗ[ℤ_[p]⟦X⟧] PicZpLambda T`. -/
def chainToPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) : ChainZpLambda T →ₗ[ℤ_[p]⟦X⟧] PicZpLambda T where
  toFun z := ⟨fun n ↦ Submodule.Quotient.mk (z.val n), fun _ _ hnm ↦ by
    rw [pushforwardPicR_mk, z.compat hnm]⟩
  map_add' x y := PicZpLambda.ext (funext fun n ↦ by
    change Submodule.Quotient.mk (x.val n + y.val n) =
      (Submodule.Quotient.mk (x.val n) : PicR ℤ_[p] (T.levelGraph n)) +
        Submodule.Quotient.mk (y.val n)
    rw [Submodule.Quotient.mk_add])
  map_smul' F z := PicZpLambda.ext (funext fun n ↦ mk_levelChain0AlgHom T n F (z.val n))

/-- Canonical $\mathbb{Z}_p\llbracket X \rrbracket$-linear map $\mathrm{Pic}^0_\Lambda \to
\mathrm{Pic}_{\mathbb{Z}_p, \Lambda}$ induced levelwise by `pPrimaryPic0ToPic0Zp`. -/
def pic0LambdaToPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) : Pic0Lambda T →ₗ[ℤ_[p]⟦X⟧] PicZpLambda T where
  toFun x := ⟨fun n ↦ (pPrimaryPic0ToPic0Zp p (T.levelGraph n) (x.val n)).1, fun n m hnm ↦ by
    have h1 := congrArg Subtype.val
      (pPrimaryPic0ToPic0Zp_pushforward p (T.levelTransitionCover hnm) (x.val m))
    rw [coe_pushforwardPic0R, x.compat hnm] at h1
    exact h1⟩
  map_add' x y := PicZpLambda.ext (funext fun n ↦ congrArg Subtype.val
    (map_add (pPrimaryPic0ToPic0Zp p (T.levelGraph n)) (x.val n) (y.val n)))
  map_smul' F x := PicZpLambda.ext (funext fun n ↦
    pPrimaryPic0ToPic0Zp_smul_level T n F (x.val n))

/-- Projective-limit degree map $\mathrm{deg}_\infty : \mathrm{Pic}_{\mathbb{Z}_p, \Lambda} \to
\mathbb{Z}_p\llbracket X \rrbracket / (X)$ sending $(q_n)_{n \ge 0} \mapsto
\mathrm{deg}_{\mathbb{Z}_p}(q_0) \bmod (X)$. -/
def degPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) :
    PicZpLambda T →ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) where
  toFun y := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
    (PowerSeries.C (degPicR ℤ_[p] (T.levelGraph 0) (y.val 0)))
  map_add' x y := by
    change Ideal.Quotient.mk _ (PowerSeries.C (degPicR ℤ_[p] _ (x.val 0 + y.val 0))) = _
    rw [map_add, map_add, map_add]
  map_smul' F y := by
    change Ideal.Quotient.mk _ (PowerSeries.C
        (degPicR ℤ_[p] (T.levelGraph 0) (levelPicZpAlgHom T 0 F (y.val 0)))) =
      F • Ideal.Quotient.mk _ (PowerSeries.C (degPicR ℤ_[p] (T.levelGraph 0) (y.val 0)))
    have hdeg0 : degPicR ℤ_[p] (T.levelGraph 0) (levelPicZpAlgHom T 0 F (y.val 0)) =
        PowerSeries.constantCoeff F * degPicR ℤ_[p] (T.levelGraph 0) (y.val 0) := by
      rw [levelPicZpAlgHom_apply,
        TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff,
        MonoidAlgebra.lift_single, LinearMap.smul_apply, map_one, one_apply_eq_self,
        map_smul, smul_eq_mul]
    rw [hdeg0, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; simp

private lemma injective_pic0LambdaToPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    Function.Injective (pic0LambdaToPicZpLambda T) := fun _ _ h12 ↦
  Pic0Lambda.ext (funext fun n ↦
    (pPrimaryPic0EquivPic0Zp p (T.levelGraph n) (hConn n)).injective
      (Subtype.ext (by
        rw [pPrimaryPic0EquivPic0Zp_apply, pPrimaryPic0EquivPic0Zp_apply]
        exact congrFun (congrArg PicZpLambda.val h12) n)))

private lemma exact_pic0Lambda_degPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X)
    (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    Function.Exact (pic0LambdaToPicZpLambda T) (degPicZpLambda T) := by
  intro y; constructor
  · intro hy0
    change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
      (PowerSeries.C (degPicR ℤ_[p] (T.levelGraph 0) (y.val 0))) = 0 at hy0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      PowerSeries.constantCoeff_C] at hy0
    have hy_ker : ∀ n : ℕ, y.val n ∈ LinearMap.ker (degPicR ℤ_[p] (T.levelGraph n)) := fun n ↦ by
      rw [LinearMap.mem_ker,
        ← degPicR_pushforwardPicR ℤ_[p] (T.levelTransitionCover (Nat.zero_le n)),
        y.compat (Nat.zero_le n), hy0]
    let xRaw : ∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p) := fun n ↦
      (pPrimaryPic0EquivPic0Zp p (T.levelGraph n) (hConn n)).symm ⟨y.val n, hy_ker n⟩
    refine ⟨⟨xRaw, fun n m hnm ↦ ?_⟩, PicZpLambda.ext (funext fun n ↦ ?_)⟩
    · refine (pPrimaryPic0EquivPic0Zp p (T.levelGraph n) (hConn n)).injective ?_
      rw [pPrimaryPic0EquivPic0Zp_apply, ← pPrimaryPic0ToPic0Zp_pushforward,
        ← pPrimaryPic0EquivPic0Zp_apply (p := p) (hY := hConn m)]
      dsimp only [xRaw]
      erw [(pPrimaryPic0EquivPic0Zp p (T.levelGraph m) (hConn m)).apply_symm_apply,
        (pPrimaryPic0EquivPic0Zp p (T.levelGraph n) (hConn n)).apply_symm_apply]
      exact Subtype.ext (by rw [coe_pushforwardPic0R, y.compat hnm])
    · change (pPrimaryPic0ToPic0Zp p (T.levelGraph n) (xRaw n)).1 = y.val n
      rw [← pPrimaryPic0EquivPic0Zp_apply (p := p) (hY := hConn n)]
      exact congrArg Subtype.val
        ((pPrimaryPic0EquivPic0Zp p (T.levelGraph n) (hConn n)).apply_symm_apply
          ⟨y.val n, hy_ker n⟩)
  · rintro ⟨x, rfl⟩
    change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)})
      (PowerSeries.C (degPicR ℤ_[p] (T.levelGraph 0)
        (pPrimaryPic0ToPic0Zp p (T.levelGraph 0) (x.val 0)).1)) = 0
    rw [LinearMap.mem_ker.mp (pPrimaryPic0ToPic0Zp p (T.levelGraph 0) (x.val 0)).2, map_zero,
      map_zero]

private lemma surjective_degPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (hX : X.Connected) :
    Function.Surjective (degPicZpLambda T) := by
  obtain ⟨v₀⟩ := (X.connected_iff.mp hX).1
  intro Q; obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective Q
  refine ⟨⟨fun n ↦
    Submodule.Quotient.mk (Finsupp.single (baseV T n v₀) (PowerSeries.constantCoeff F)),
    fun _ _ hnm ↦ by
      rw [pushforwardPicR_mk, pushforwardChain0R_single, T.levelTransitionCover_mapV_one]⟩, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) (PowerSeries.C _) = _
  rw [degPicR_mk, degMapR_single, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    PowerSeries.X_dvd_iff]; simp

end ProjectiveLimitCarriers

/-! ### §2. Square Free Resolution of `PicZpLambda` over $\mathbb{Z}_p\llbracket X \rrbracket$ -/

section SquareResolution

private lemma levelCoordinate_binomialSeries (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ℤ_[p]) :
    TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n
        (PowerSeries.binomialSeries ℤ_[p] a) =
      MonoidAlgebra.single (Multiplicative.ofAdd (PadicInt.toZModPow n a)) 1 := by
  set k : ℕ := (PadicInt.toZModPow n a).val
  have hker : a - (k : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow n (p := p)).symm ▸ hker)
  have h0 : TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n
      (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) ^ n * b) - 1) = 0 :=
    (TauCeti.Iwasawa.levelCoordinate_eq_zero_iff (p_mem_maximalIdeal_padicInt p) n _).mpr
      (one_add_X_pow_sub_one_dvd_binomialSeries_mul p n b)
  have h1 : TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n
      (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) ^ n * b)) = 1 :=
    sub_eq_zero.mp (by rwa [map_sub, map_one] at h0)
  conv_lhs => rw [show a = (k : ℤ_[p]) + (p : ℤ_[p]) ^ n * b by linear_combination hb]
  rw [PowerSeries.binomialSeries_add, map_mul, PowerSeries.binomialSeries_nat,
    TauCeti.Iwasawa.levelCoordinate_one_add_X_pow, h1, mul_one]
  congr 2; exact ZMod.natCast_zmod_val _

private def basisChain {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)
    (v : X.V) : ChainZpLambda T where
  val n := Finsupp.single (baseV T n v) 1
  compat _ _ hnm := by rw [pushforwardChain0R_single, T.levelTransitionCover_mapV_one]

private def orbitLift {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)
    (n : ℕ) (v : X.V) :
    MonoidAlgebra ℤ_[p] (levelGroup p n) →ₗ[ℤ_[p]] Chain0 ℤ_[p] (T.levelGraph n) :=
  (Finsupp.lmapDomain ℤ_[p] ℤ_[p] (mkV T n v)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ_[p]).toLinearMap

@[simp] private lemma orbitLift_single {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (n : ℕ) (v : X.V) (τ : levelGroup p n) (r : ℤ_[p]) :
    orbitLift T n v (MonoidAlgebra.single τ r) = Finsupp.single (mkV T n v τ) r := by
  simp [orbitLift]

private lemma smul_basisChain_val {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (F : ℤ_[p]⟦X⟧) (v : X.V) (n : ℕ) :
    (F • basisChain T v).val n =
      orbitLift T n v (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F) := by
  change levelChain0AlgHom T n F (Finsupp.single (baseV T n v) 1) = _
  rw [levelChain0AlgHom_apply]
  generalize TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F = A
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [map_add, h1, h2]
  | single τ r =>
    rw [MonoidAlgebra.lift_single, LinearMap.smul_apply, levelChain0Act_apply, smulChain0R_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, orbitLift_single]; congr 1
    change (⟨v, QuotientGroup.mk (τ * 1)⟩ : (T.levelGraph n).V) = mkV T n v τ; rw [mul_one]

private lemma orbitLift_apply_ne {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (n : ℕ) {v : X.V} (A : MonoidAlgebra ℤ_[p] (levelGroup p n))
    (w : (T.levelGraph n).V) (hw : w.base ≠ v) :
    orbitLift T n v A w = 0 := by
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [map_add, h1, h2]
  | single τ r =>
    rw [orbitLift_single]
    exact Finsupp.single_eq_of_ne' fun h ↦ hw (congrArg VoltageVertex.base h).symm

private lemma orbitLift_apply_of_levelSubgroup_eq_bot {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (n : ℕ) {v : X.V} (hbot : T.levelSubgroup n v = ⊥)
    (A : MonoidAlgebra ℤ_[p] (levelGroup p n)) (σ : levelGroup p n) :
    orbitLift T n v A (mkV T n v σ) = A.coeff σ := by
  classical
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [map_add, h1, h2]
  | single τ r =>
    rw [orbitLift_single, Finsupp.single_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : τ = σ
    · subst h; simp
    · have hne : mkV T n v τ ≠ mkV T n v σ := fun heq ↦ h <| by
        have hm := QuotientGroup.eq.mp (eq_of_heq (VoltageVertex.mk.inj heq).2)
        rw [hbot, Subgroup.mem_bot, inv_mul_eq_one] at hm; exact hm
      simp [h, hne]

private def chainPresentation {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Fintype X.V]
    (T : ZpVoltageTower p X) :
    (T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] ChainZpLambda T where
  toFun Φ := ∑ i : T.UnrV ⊕ T.RamV, Φ i • basisChain T (T.unrSumRamEquiv i)
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
    Finset.smul_sum]

private lemma chainPresentation_val_unr {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) (Φ : T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧)
    (u : T.UnrV) (n : ℕ) (σ : levelGroup p n) :
    (chainPresentation T Φ).val n (mkV T n u.1 σ) =
      (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n
        (Φ (Sum.inl u))).coeff σ := by
  classical
  let ev : ChainZpLambda T →+ ℤ_[p] :=
    { toFun := fun z ↦ z.val n (mkV T n u.1 σ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev (∑ i, Φ i • basisChain T (T.unrSumRamEquiv i)) = _
  rw [map_sum, Finset.sum_eq_single (Sum.inl u)]
  · change (Φ (Sum.inl u) • basisChain T (T.unrSumRamEquiv (Sum.inl u))).val n (mkV T n u.1 σ) = _
    rw [T.unrSumRamEquiv_inl, smul_basisChain_val, orbitLift_apply_of_levelSubgroup_eq_bot T n
      (T.levelSubgroup_eq_bot_of_eq_bot n ((T.mem_unramifiedFinset u.1).mp u.2))]
  · intro j _ hj
    change (Φ j • basisChain T (T.unrSumRamEquiv j)).val n (mkV T n u.1 σ) = 0
    rw [smul_basisChain_val]
    exact orbitLift_apply_ne T n _ _ fun hbase ↦
      hj (T.unrSumRamEquiv.injective (hbase.symm.trans (T.unrSumRamEquiv_inl u).symm))
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma chainPresentation_val_ram_at_ramExp {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) (Φ : T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧) (v : T.RamV)
    (σ : levelGroup p (T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) :
    let k := T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
    (chainPresentation T Φ).val k (mkV T k v.1 σ) =
      (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) k
        (Φ (Sum.inr v))).coeff σ := by
  classical
  intro k
  have hv : T.𝒢 v.1 ≠ ⊥ := (T.mem_ramifiedFinset v.1).mp v.2
  have hbot : T.levelSubgroup k v.1 = ⊥ := by
    rw [T.levelSubgroup_eq_ker_transitionGroupHom hv le_rfl, transitionGroupHom_refl]
    exact MonoidHom.ker_id
  let ev : ChainZpLambda T →+ ℤ_[p] :=
    { toFun := fun z ↦ z.val k (mkV T k v.1 σ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev (∑ i, Φ i • basisChain T (T.unrSumRamEquiv i)) = _
  rw [map_sum, Finset.sum_eq_single (Sum.inr v)]
  · change (Φ (Sum.inr v) • basisChain T (T.unrSumRamEquiv (Sum.inr v))).val k (mkV T k v.1 σ) = _
    rw [T.unrSumRamEquiv_inr, smul_basisChain_val, orbitLift_apply_of_levelSubgroup_eq_bot T k hbot]
  · intro j _ hj
    change (Φ j • basisChain T (T.unrSumRamEquiv j)).val k (mkV T k v.1 σ) = 0
    rw [smul_basisChain_val]
    exact orbitLift_apply_ne T k _ _ fun hbase ↦
      hj (T.unrSumRamEquiv.injective (hbase.symm.trans (T.unrSumRamEquiv_inr v).symm))
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma chainZpLambda_eq_above_ram_of_eq_at_ramExp {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] (T : ZpVoltageTower p X) (z₁ z₂ : ChainZpLambda T) {v : X.V} (hv : T.𝒢 v ≠ ⊥)
    (hk : ∀ c : levelGroup p (T.ramExp v hv) ⧸ T.levelSubgroup (T.ramExp v hv) v,
      z₁.val (T.ramExp v hv) ⟨v, c⟩ = z₂.val (T.ramExp v hv) ⟨v, c⟩) :
    ∀ (n : ℕ) (w : (T.levelGraph n).V), w.base = v → z₁.val n w = z₂.val n w := by
  classical
  let _ := Fintype.ofFinite X.V; set k := T.ramExp v hv; intro n w hw
  by_cases hkn : k ≤ n
  · have hbij := T.bijective_quotientMap_of_ne_bot hv hkn
    have hpush : ∀ z : ChainZpLambda T, z.val k ((T.levelTransitionCover hkn).mapV w) = z.val n w :=
      fun z ↦ by
        rw [← z.compat hkn, pushforwardChain0R_apply]
        refine Finset.sum_eq_single w (fun w' hw' hne ↦ ?_) fun h ↦ by
          have hwmem : w ∈ Finset.univ.filter (fun w₁ ↦
              (T.levelTransitionCover hkn).mapV w₁ = (T.levelTransitionCover hkn).mapV w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
          exact absurd hwmem h
        exfalso; apply hne
        have hm := (Finset.mem_filter.mp hw').2
        have hb' : w'.base = v := (levelTransitionCover_mapV_base T hkn w').symm.trans
          ((congrArg VoltageVertex.base hm).trans
            ((levelTransitionCover_mapV_base T hkn w).trans hw))
        rcases w with ⟨vb, cw⟩; have hvb : vb = v := hw; subst vb
        rcases w' with ⟨vb', cw'⟩; have hvb' : vb' = v := hb'; subst vb'
        refine congrArg (VoltageVertex.mk v) ?_
        induction cw using Quotient.inductionOn' with
        | h σ₁ =>
          induction cw' using Quotient.inductionOn' with
          | h σ₂ =>
            have hm' : QuotientGroup.map (T.levelSubgroup n v) (T.levelSubgroup k v)
                (transitionGroupHom p hkn) (T.levelSubgroup_le_comap_transition hkn v)
                (QuotientGroup.mk σ₂) =
                QuotientGroup.map (T.levelSubgroup n v) (T.levelSubgroup k v)
                  (transitionGroupHom p hkn) (T.levelSubgroup_le_comap_transition hkn v)
                  (QuotientGroup.mk σ₁) := by
              rw [QuotientGroup.map_mk, QuotientGroup.map_mk]
              have hm0 := hm
              change (T.levelTransitionCover hkn).mapV ⟨v, QuotientGroup.mk σ₂⟩ =
                (T.levelTransitionCover hkn).mapV ⟨v, QuotientGroup.mk σ₁⟩ at hm0
              rw [T.levelTransitionCover_mapV_mk, T.levelTransitionCover_mapV_mk] at hm0
              exact eq_of_heq (VoltageVertex.mk.inj hm0).2
            have hres : (QuotientGroup.mk σ₂ : levelGroup p n ⧸ T.levelSubgroup n v) =
                QuotientGroup.mk σ₁ := hbij.1 hm'
            exact hres
    rw [← hpush z₁, ← hpush z₂]
    have hmb : ((T.levelTransitionCover hkn).mapV w).base = v :=
      (levelTransitionCover_mapV_base T hkn w).trans hw
    rcases hmw : (T.levelTransitionCover hkn).mapV w with ⟨vb, cw⟩
    have hvb : vb = v := by simpa [hmw] using hmb
    subst hvb; exact hk cw
  · have hnk : n ≤ k := Nat.le_of_not_ge hkn
    rw [← z₁.compat hnk, ← z₂.compat hnk, pushforwardChain0R_apply, pushforwardChain0R_apply]
    refine Finset.sum_congr rfl fun w' hw' ↦ ?_
    have hb : w'.base = v := (levelTransitionCover_mapV_base T hnk w').symm.trans
      ((congrArg VoltageVertex.base (Finset.mem_filter.mp hw').2).trans hw)
    rcases w' with ⟨vb', cw'⟩; obtain rfl : vb' = v := hb; exact hk cw'

private lemma surjective_chainPresentation {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) :
    Function.Surjective (chainPresentation T) := by
  classical
  intro z
  have hunr : ∀ u : T.UnrV, ∃ Fu : ℤ_[p]⟦X⟧, ∀ (n : ℕ) (σ : levelGroup p n),
      (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n Fu).coeff σ =
        z.val n (mkV T n u.1 σ) := fun u ↦ by
    have hu : T.𝒢 u.1 = ⊥ := (T.mem_unramifiedFinset u.1).mp u.2
    let A : ∀ n : ℕ, MonoidAlgebra ℤ_[p] (levelGroup p n) := fun n ↦
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      have : Finite (levelGroup p n) := Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun σ ↦ z.val n (mkV T n u.1 σ))
    have hA_mem : A ∈ TauCeti.Iwasawa.levelLimit p ℤ_[p] := by
      rw [TauCeti.Iwasawa.mem_levelLimit]; intro n m hnm
      refine MonoidAlgebra.ext (Finsupp.ext fun τ ↦ ?_)
      rw [levelTransition_apply_eq_mapDomain_transitionGroupHom, MonoidAlgebra.coeff_mapDomain]
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      have : Fintype (levelGroup p m) := Fintype.ofEquiv (ZMod (p ^ m)) Multiplicative.ofAdd
      have hmap : Finsupp.mapDomain (transitionGroupHom p hnm) (A m).coeff τ =
          ∑ σ ∈ Finset.univ.filter (fun σ : levelGroup p m ↦ transitionGroupHom p hnm σ = τ),
            z.val m (mkV T m u.1 σ) := by
        change Finsupp.lmapDomain ℤ_[p] ℤ_[p] (transitionGroupHom p hnm) (A m).coeff τ = _
        conv_lhs => rw [← Finsupp.univ_sum_single (A m).coeff, map_sum]
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [← Finsupp.lapply_apply (R := ℤ_[p]) τ, map_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp [A, Finsupp.single_apply]
      rw [hmap, show (A n).coeff τ = z.val n (mkV T n u.1 τ) by simp [A], ← z.compat hnm,
        pushforwardChain0R_apply]
      refine Finset.sum_bij (fun σ _ ↦ mkV T m u.1 σ)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [T.levelTransitionCover_mapV_mk, (Finset.mem_filter.mp hσ).2]⟩)
        (fun σ₁ _ σ₂ _ h12 ↦ by
          have hm := QuotientGroup.eq.mp (eq_of_heq (VoltageVertex.mk.inj h12).2)
          rwa [T.levelSubgroup_eq_bot_of_eq_bot m hu, Subgroup.mem_bot, inv_mul_eq_one] at hm)
        (fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          have hb : w.base = u.1 :=
            (levelTransitionCover_mapV_base T hnm w).symm.trans (VoltageVertex.mk.inj hw.2).1
          rcases w with ⟨vb, cw⟩; obtain rfl : vb = u.1 := hb
          induction cw using Quotient.inductionOn' with
          | h σ =>
            refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            have hm := hw.2; rw [T.levelTransitionCover_mapV_mk] at hm
            have hm2 := QuotientGroup.eq.mp (eq_of_heq (VoltageVertex.mk.inj hm).2)
            rwa [T.levelSubgroup_eq_bot_of_eq_bot n hu, Subgroup.mem_bot, inv_mul_eq_one] at hm2)
        fun _ _ ↦ rfl
    refine ⟨(TauCeti.Iwasawa.iwasawaCoordinateEquiv (p_mem_maximalIdeal_padicInt p)).symm
      ⟨A, hA_mem⟩, fun n σ ↦ ?_⟩
    rw [TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm]; simp [A]
  have hram : ∀ v : T.RamV, ∃ Fv : ℤ_[p]⟦X⟧,
      let k := T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
      ∀ σ : levelGroup p k,
        (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) k Fv).coeff σ =
          z.val k (mkV T k v.1 σ) := fun v ↦ by
    set k := T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    have : Finite (levelGroup p k) := Finite.of_equiv (ZMod (p ^ k)) Multiplicative.ofAdd
    let B : MonoidAlgebra ℤ_[p] (levelGroup p k) :=
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun σ ↦ z.val k (mkV T k v.1 σ))
    obtain ⟨Fv, hFv⟩ :=
      TauCeti.Iwasawa.levelCoordinate_surjective (p_mem_maximalIdeal_padicInt p) k B
    exact ⟨Fv, fun σ ↦ by rw [hFv]; simp [B]⟩
  let Φ : T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧ :=
    Sum.elim (fun u ↦ (hunr u).choose) (fun v ↦ (hram v).choose)
  refine ⟨Φ, ChainZpLambda.ext (funext fun n ↦ Finsupp.ext fun w ↦ ?_)⟩
  by_cases hw : w.base ∈ T.unramifiedFinset
  · rcases w with ⟨vb, cw⟩
    induction cw using Quotient.inductionOn' with
    | h σ => exact (chainPresentation_val_unr T Φ ⟨vb, hw⟩ n σ).trans ((hunr _).choose_spec n σ)
  · have hv_ne : T.𝒢 w.base ≠ ⊥ := (T.mem_unramifiedFinset w.base).not.mp hw
    refine chainZpLambda_eq_above_ram_of_eq_at_ramExp T (chainPresentation T Φ) z hv_ne
      (fun c ↦ ?_) n w rfl
    induction c using Quotient.inductionOn' with
    | h σ =>
      let vr : T.RamV := ⟨w.base, (T.mem_ramifiedFinset w.base).mpr hv_ne⟩
      exact (chainPresentation_val_ram_at_ramExp T Φ vr σ).trans ((hram vr).choose_spec σ)

private lemma mem_ker_chainPresentation_iff {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) (Φ : T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧) :
    Φ ∈ LinearMap.ker (chainPresentation T) ↔
      (∀ u : T.UnrV, Φ (Sum.inl u) = 0) ∧
      (∀ v : T.RamV,
        ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
          p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) - 1) ∣ Φ (Sum.inr v)) := by
  rw [LinearMap.mem_ker]; constructor
  · intro h0
    refine ⟨fun u ↦ TauCeti.Iwasawa.iwasawaCoordinate_injective (p_mem_maximalIdeal_padicInt p)
      (funext fun n ↦ MonoidAlgebra.ext (Finsupp.ext fun σ ↦ by
        rw [TauCeti.Iwasawa.iwasawaCoordinate_apply, map_zero, Pi.zero_apply,
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← chainPresentation_val_unr T Φ u n σ, h0,
          ChainZpLambda.zero_val, Finsupp.zero_apply])),
      fun v ↦ by
        rw [← TauCeti.Iwasawa.levelCoordinate_eq_zero_iff (p_mem_maximalIdeal_padicInt p)]
        refine MonoidAlgebra.ext (Finsupp.ext fun σ ↦ ?_)
        rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          ← chainPresentation_val_ram_at_ramExp T Φ v σ, h0, ChainZpLambda.zero_val,
          Finsupp.zero_apply]⟩
  · rintro ⟨hunr, hram⟩
    refine ChainZpLambda.ext (funext fun n ↦ Finsupp.ext fun w ↦ ?_)
    rw [ChainZpLambda.zero_val, Finsupp.zero_apply]
    by_cases hw : w.base ∈ T.unramifiedFinset
    · rcases w with ⟨vb, cw⟩
      induction cw using Quotient.inductionOn' with
      | h σ =>
        rw [chainPresentation_val_unr T Φ ⟨vb, hw⟩ n σ, hunr _, map_zero,
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · have hv_ne : T.𝒢 w.base ≠ ⊥ := (T.mem_unramifiedFinset w.base).not.mp hw
      refine chainZpLambda_eq_above_ram_of_eq_at_ramExp T (chainPresentation T Φ) 0 hv_ne
        (fun c ↦ ?_) n w rfl
      induction c using Quotient.inductionOn' with
      | h σ =>
        have h0 : (0 : ChainZpLambda T).val (T.ramExp w.base hv_ne)
            (mkV T (T.ramExp w.base hv_ne) w.base σ) = 0 := rfl
        rw [h0, chainPresentation_val_ram_at_ramExp T Φ
          ⟨w.base, (T.mem_ramifiedFinset w.base).mpr hv_ne⟩ σ,
          (TauCeti.Iwasawa.levelCoordinate_eq_zero_iff (p_mem_maximalIdeal_padicInt p) _ _).mpr
            (hram _), MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private def unramifiedToRamifiedLapBlock {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) :
    Matrix T.RamV T.UnrV ℤ_[p]⟦X⟧ :=
  Matrix.of fun v u' ↦
    -∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = v.1),
      PowerSeries.binomialSeries ℤ_[p] (T.α s)

private def picZpRelMatrix {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) :
    Matrix (T.UnrV ⊕ T.RamV) (T.UnrV ⊕ T.RamV) ℤ_[p]⟦X⟧ :=
  Matrix.fromBlocks (T.unramifiedDegMatrix - T.unramifiedRhoAdjMatrix) 0
    (unramifiedToRamifiedLapBlock T)
    (Matrix.diagonal fun v : T.RamV ↦
      (1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
        p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) - 1)

private lemma laplacianOp_levelChain0AlgHom {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.E] (T : ZpVoltageTower p X) (n : ℕ) (F : ℤ_[p]⟦X⟧)
    (c : Chain0 ℤ_[p] (T.levelGraph n)) :
    laplacianOp ℤ_[p] (T.levelGraph n) (levelChain0AlgHom T n F c) =
      levelChain0AlgHom T n F (laplacianOp ℤ_[p] (T.levelGraph n) c) := by
  rw [levelChain0AlgHom_apply, levelChain0AlgHom_apply]
  generalize TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F = A
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply]; rw [h1, h2]
  | single g r =>
    simp only [MonoidAlgebra.lift_single, LinearMap.smul_apply, map_smul, levelChain0Act_apply]
    congr 1
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hc1 hc2 => simp [map_add, hc1, hc2]
    | single w a =>
      have h1 : Finsupp.single w a = a • Finsupp.single w (1 : ℤ_[p]) := by simp
      rw [h1]; simp only [map_smul]
      rw [show (smulChain0R ℤ_[p] g) (Finsupp.single w (1 : ℤ_[p])) =
          Finsupp.single (g • w) 1 from smulChain0R_single ℤ_[p] g w 1,
        ← smulChain0R_laplacianOp_single]

private lemma laplacianOp_basisChain_unr {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (u' : T.UnrV) (n : ℕ) :
    laplacianOp ℤ_[p] (T.levelGraph n) ((basisChain T u'.1).val n) =
      (chainPresentation T
        ((picZpRelMatrix T).mulVecLin (Pi.single (Sum.inl u') 1))).val n := by
  classical
  have hu' : T.𝒢 u'.1 = ⊥ := (T.mem_unramifiedFinset u'.1).mp u'.2
  have hbot : T.levelSubgroup n u'.1 = ⊥ := T.levelSubgroup_eq_bot_of_eq_bot n hu'
  have hval : valency (T.levelGraph n) (baseV T n u'.1) = valency X u'.1 := by
    have hv1 := (T.levelBaseCover n).valency_eq_ramIdx_mul (baseV T n u'.1)
    rwa [T.levelBaseCover_ramIdx, T.levelBaseCover_mapV, T.card_levelSubgroup_of_eq_bot n hu',
      one_mul] at hv1
  have hsrc_one : ∀ (s : X.E) (σ : levelGroup p n),
      (T.levelGraph n).src ⟨s, σ⟩ = baseV T n u'.1 → σ = 1 := fun s σ h ↦ by
    have hs : X.src s = u'.1 := congrArg VoltageVertex.base h
    have h' : (⟨X.src s, QuotientGroup.mk σ⟩ : (T.levelGraph n).V) =
        ⟨X.src s, QuotientGroup.mk 1⟩ := h.trans (congrArg (VoltageVertex.mk · 1) hs.symm)
    have hm := QuotientGroup.eq.mp (eq_of_heq (VoltageVertex.mk.inj h').2)
    rw [hs, hbot, Subgroup.mem_bot, mul_one, inv_eq_one] at hm; exact hm
  change laplacianOp ℤ_[p] (T.levelGraph n) (Finsupp.single (baseV T n u'.1) 1) = _
  rw [laplacianOp_apply, valencyOp_single, hval, adjOp_single_outgoingDarts]
  have hout : ∑ e ∈ outgoingDarts (T.levelGraph n) (baseV T n u'.1),
        Finsupp.single ((T.levelGraph n).tgt e) (1 : ℤ_[p]) =
      ∑ s ∈ outgoingDarts X u'.1,
        (PowerSeries.binomialSeries ℤ_[p] (T.α s) • basisChain T (X.tgt s)).val n := by
    refine Finset.sum_bij (fun e _ ↦ e.edge)
      (fun e he ↦ (mem_outgoingDarts X u'.1 e.edge).mpr
        (congrArg VoltageVertex.base ((mem_outgoingDarts _ _ e).mp he)))
      (fun ⟨s₁, σ₁⟩ h1 ⟨s₂, σ₂⟩ h2 heq ↦ by
        dsimp at heq; subst heq
        rw [hsrc_one s₁ σ₁ ((mem_outgoingDarts _ _ _).mp h1),
          hsrc_one s₁ σ₂ ((mem_outgoingDarts _ _ _).mp h2)])
      (fun s hs ↦ ⟨(⟨s, 1⟩ : VoltageDart X (levelGroup p n)),
        (mem_outgoingDarts (T.levelGraph n) _ ⟨s, 1⟩).mpr
          (congrArg (VoltageVertex.mk · 1) ((mem_outgoingDarts X u'.1 s).mp hs)), rfl⟩)
      fun e he ↦ by
        rcases e with ⟨s, σ⟩
        have hσ := hsrc_one s σ ((mem_outgoingDarts _ _ _).mp he); subst hσ
        rw [smul_basisChain_val, levelCoordinate_binomialSeries, orbitLift_single]
        change Finsupp.single (⟨X.tgt s, QuotientGroup.mk (1 * T.levelVoltage n s)⟩ :
          (T.levelGraph n).V) 1 = _
        rw [one_mul, T.levelVoltage_def]; rfl
  have hval_smul : (valency X u'.1 : ℤ_[p]) • Finsupp.single (baseV T n u'.1) (1 : ℤ_[p]) =
      ((valency X u'.1 : ℤ_[p]⟦X⟧) • basisChain T u'.1).val n := by
    rw [smul_basisChain_val, ← map_natCast (PowerSeries.C (R := ℤ_[p])),
      TauCeti.Iwasawa.levelCoordinate_C, orbitLift_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]; rfl
  rw [hout, hval_smul]
  suffices hchain : (valency X u'.1 : ℤ_[p]⟦X⟧) • basisChain T u'.1 -
      ∑ s ∈ outgoingDarts X u'.1,
        PowerSeries.binomialSeries ℤ_[p] (T.α s) • basisChain T (X.tgt s) =
      chainPresentation T ((picZpRelMatrix T).mulVecLin (Pi.single (Sum.inl u') 1)) by
    let ev : ChainZpLambda T →+ Chain0 ℤ_[p] (T.levelGraph n) :=
      { toFun := fun z ↦ z.val n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hsub := congrArg ev hchain; rw [map_sub, map_sum] at hsub; exact hsub
  change _ = ∑ i : T.UnrV ⊕ T.RamV,
    ((picZpRelMatrix T *ᵥ Pi.single (Sum.inl u') 1) i) • basisChain T (T.unrSumRamEquiv i)
  simp only [Matrix.mulVec_single_one, Fintype.sum_sum_type]
  have hfiber : ∑ s ∈ outgoingDarts X u'.1,
        PowerSeries.binomialSeries ℤ_[p] (T.α s) • basisChain T (X.tgt s) =
      ∑ w : X.V, (∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = w),
        PowerSeries.binomialSeries ℤ_[p] (T.α s)) • basisChain T w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := X.tgt) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show (outgoingDarts X u'.1).filter (fun s ↦ X.tgt s = w) =
        Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = w) from by
        ext s; simp [mem_outgoingDarts], Finset.sum_smul]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.2]
  rw [hfiber, ← T.unrSumRamEquiv.sum_comp, Fintype.sum_sum_type]
  have hdeg_split : (valency X u'.1 : ℤ_[p]⟦X⟧) • basisChain T u'.1 =
      ∑ u : T.UnrV, T.unramifiedDegMatrix u u' • basisChain T u.1 := by
    rw [Finset.sum_eq_single u']
    · simp [T.unramifiedDegMatrix_def]
    · intro u _ hu; simp [T.unramifiedDegMatrix_def, Matrix.diagonal_apply_ne _ hu]
    · exact fun h ↦ absurd (Finset.mem_univ u') h
  rw [hdeg_split, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, sub_eq_add_neg]; congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [T.unrSumRamEquiv_inl, ← sub_smul, ← ZpVoltageTower.unramifiedRhoAdjMatrix_apply]
    change (T.unramifiedDegMatrix u u' - T.unramifiedRhoAdjMatrix u u') • basisChain T u.1 =
      (picZpRelMatrix T).col (Sum.inl u') (Sum.inl u) • basisChain T u.1
    rw [Matrix.col_apply, picZpRelMatrix, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [T.unrSumRamEquiv_inr, ← neg_smul]
    change (-∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = v.1),
        PowerSeries.binomialSeries ℤ_[p] (T.α s)) • basisChain T v.1 =
      (picZpRelMatrix T).col (Sum.inl u') (Sum.inr v) • basisChain T v.1
    simp [picZpRelMatrix, unramifiedToRamifiedLapBlock]

private lemma laplacianOp_chainPresentation_unr {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (αU : T.UnrV → ℤ_[p]⟦X⟧) (n : ℕ) :
    laplacianOp ℤ_[p] (T.levelGraph n) ((chainPresentation T (Sum.elim αU 0)).val n) =
      (chainPresentation T ((picZpRelMatrix T).mulVecLin (Sum.elim αU 0))).val n := by
  classical
  let singleInl : T.UnrV → (T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧) := fun u' ↦ Pi.single (Sum.inl u') 1
  have hdecomp : (Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧)) = ∑ u' : T.UnrV, αU u' • singleInl u' := by
    ext (u | v)
    · simp only [Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singleInl]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; simp [Pi.single_eq_of_ne (fun h ↦ hu' (Sum.inl.inj h).symm)]
      · exact fun h ↦ absurd (Finset.mem_univ u) h
    · simp [singleInl]
  let ev : ChainZpLambda T →+ Chain0 ℤ_[p] (T.levelGraph n) :=
    { toFun := fun z ↦ z.val n, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change laplacianOp ℤ_[p] (T.levelGraph n) (ev (chainPresentation T (Sum.elim αU 0))) =
    ev (chainPresentation T ((picZpRelMatrix T).mulVecLin (Sum.elim αU 0)))
  rw [hdecomp, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
  have hsingle : chainPresentation T (singleInl u') = basisChain T u'.1 := by
    change ∑ i, singleInl u' i • basisChain T (T.unrSumRamEquiv i) = _
    rw [Finset.sum_eq_single (Sum.inl u')]
    · simp [singleInl]
    · intro j _ hj; simp [singleInl, Pi.single_eq_of_ne hj]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  change laplacianOp ℤ_[p] (T.levelGraph n)
      ((αU u' • chainPresentation T (singleInl u')).val n) =
    (αU u' • chainPresentation T ((picZpRelMatrix T).mulVecLin (singleInl u'))).val n
  rw [hsingle, ChainZpLambda.smul_val, laplacianOp_levelChain0AlgHom,
    laplacianOp_basisChain_unr, ChainZpLambda.smul_val]

private lemma continuous_linearMap_pi {p : ℕ} [Fact p.Prime] {I J : Type*} [Finite I]
    (L : (I → ℤ_[p]) →ₗ[ℤ_[p]] (J → ℤ_[p])) : Continuous L := by
  classical
  let _ := Fintype.ofFinite I
  have hL : (L : (I → ℤ_[p]) → (J → ℤ_[p])) =
      fun f j ↦ ∑ i : I, f i * L (Pi.single (M := fun _ ↦ ℤ_[p]) i 1) j := by
    ext f j
    have hf : ∑ i : I, f i • Pi.single (M := fun _ ↦ ℤ_[p]) i 1 = f := by
      ext i'; rw [Finset.sum_apply, Finset.sum_eq_single i']
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    conv_lhs => rw [← hf]
    simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hL]; refine continuous_pi fun j ↦ ?_
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : I → ℤ_[p] ↦ (0 : ℤ_[p]))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((continuous_apply i).mul continuous_const).add ih

private lemma pushforwardChain0R_trans {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (c : Chain0 ℤ_[p] (T.levelGraph l)) :
    pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm)
        (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hml) c) =
      pushforwardChain0R ℤ_[p] (T.levelTransitionCover (hnm.trans hml)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [map_add, h1, h2]
  | single w a => simp [T.levelTransitionCover_trans_mapV hnm hml w]

private lemma exists_chainZpLambda_of_compact_tower {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] (T : ZpVoltageTower p X)
    (P : ∀ n : ℕ, ℕ → Set ((T.levelGraph n).V → ℤ_[p]))
    (hP_anti : ∀ n N, P n (N + 1) ⊆ P n N)
    (hP_closed : ∀ n N, IsClosed (P n N))
    (hP_wit : ∀ N : ℕ, ∃ c : Chain0 ℤ_[p] (T.levelGraph N), ∀ n (hn : n ≤ N),
      (Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (T.levelGraph n).V)
        (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn) c) ∈ P n N) :
    ∃ z : ChainZpLambda T, ∀ n N : ℕ,
      (Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (T.levelGraph n).V) (z.val n) ∈ P n N := by
  classical
  have hP_anti_le : ∀ n N M, N ≤ M → P n M ⊆ P n N := fun n N M hNM ↦ by
    induction M, hNM using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact (hP_anti n k).trans ih
  let eFn := fun n ↦ Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (T.levelGraph n).V
  let pushFn : ∀ {n m : ℕ} (hnm : n ≤ m),
      ((T.levelGraph m).V → ℤ_[p]) →ₗ[ℤ_[p]] ((T.levelGraph n).V → ℤ_[p]) :=
    fun hnm ↦ (eFn _).toLinearMap ∘ₗ pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm) ∘ₗ
      (eFn _).symm.toLinearMap
  let FnSpace := ∀ n : ℕ, (T.levelGraph n).V → ℤ_[p]
  let K : ℕ → Set FnSpace := fun N ↦
    (⋂ (n : ℕ) (_ : n ≤ N), {f : FnSpace | f n ∈ P n N}) ∩
    (⋂ (n : ℕ) (m : ℕ) (hnm : n ≤ m) (_ : m ≤ N), {f : FnSpace | pushFn hnm (f m) = f n})
  have hK_anti : ∀ N, K (N + 1) ⊆ K N := fun N f ⟨h1, h2⟩ ↦
    ⟨Set.mem_iInter₂.mpr fun n hn ↦ hP_anti n N (Set.mem_iInter₂.mp h1 n (Nat.le_succ_of_le hn)),
      Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mpr fun hnm ↦
        Set.mem_iInter.mpr fun hm ↦ Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp
          (Set.mem_iInter.mp h2 n) m) hnm) (Nat.le_succ_of_le hm)⟩
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    IsClosed.inter
      (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
        (hP_closed n N).preimage (continuous_apply n))
      (isClosed_iInter fun n ↦ isClosed_iInter fun m ↦ isClosed_iInter fun hnm ↦
        isClosed_iInter fun _ ↦ isClosed_eq
          ((continuous_linearMap_pi (pushFn hnm)).comp (continuous_apply m)) (continuous_apply n))
  have hK_ne : ∀ N, (K N).Nonempty := fun N ↦ by
    obtain ⟨c, hc⟩ := hP_wit N
    let fN : FnSpace := fun n ↦
      if hn : n ≤ N then eFn n (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn) c) else 0
    refine ⟨fN, Set.mem_iInter₂.mpr fun n hn ↦ ?_, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr
      fun m ↦ Set.mem_iInter.mpr fun hnm ↦ Set.mem_iInter.mpr fun hm ↦ ?_⟩
    · have hfn : fN n = eFn n (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn) c) := by
        simp only [fN, hn, ↓reduceDIte]
      change fN n ∈ P n N; rw [hfn]; exact hc n hn
    · have hfm : fN m = eFn m (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hm) c) := by
        simp only [fN, hm, ↓reduceDIte]
      have hfn : fN n = eFn n (pushforwardChain0R ℤ_[p]
          (T.levelTransitionCover (hnm.trans hm)) c) := by
        simp only [fN, hnm.trans hm, ↓reduceDIte]
      change pushFn hnm (fN m) = fN n
      rw [hfm, hfn]; simp [pushFn, pushforwardChain0R_trans T hnm hm]
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hK_anti hK_ne (hK_closed 0).isCompact hK_closed
  refine ⟨⟨fun n ↦ (eFn n).symm (f n), fun n m hnm ↦ ?_⟩, fun n N ↦ ?_⟩
  · have hm := (Set.mem_iInter.mp hf m).2
    have heq := Set.mem_iInter.mp (Set.mem_iInter.mp
      (Set.mem_iInter.mp (Set.mem_iInter.mp hm n) m) hnm) le_rfl
    exact (eFn n).injective (by simpa [pushFn] using heq)
  · exact hP_anti_le n N (max n N) (le_max_right n N) (by
      simpa [eFn] using Set.mem_iInter₂.mp (Set.mem_iInter.mp hf (max n N)).1 n (le_max_left n N))

private lemma surjective_chainToPicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X) :
    Function.Surjective (chainToPicZpLambda T) := by
  classical
  let _ := Fintype.ofFinite X.V; let _ := Fintype.ofFinite X.E
  intro y
  have hc₀ : ∀ n, ∃ c : Chain0 ℤ_[p] (T.levelGraph n), Submodule.Quotient.mk c = y.val n :=
    fun n ↦ Submodule.Quotient.mk_surjective _ (y.val n)
  let eFn := fun n ↦ Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (T.levelGraph n).V
  let lapFn := fun n ↦ (eFn n).toLinearMap ∘ₗ laplacianOp ℤ_[p] (T.levelGraph n) ∘ₗ
    (eFn n).symm.toLinearMap
  obtain ⟨z, hz⟩ := exists_chainZpLambda_of_compact_tower T
    (fun n _ ↦ {g | g - eFn n (hc₀ n).choose ∈ Set.range (lapFn n)})
    (fun _ _ _ h ↦ h)
    (fun n _ ↦ (isCompact_range (continuous_linearMap_pi (lapFn n))).isClosed.preimage
      (continuous_id.sub continuous_const))
    fun N ↦ ⟨(hc₀ N).choose, fun n hn ↦ by
      change eFn n _ - eFn n (hc₀ n).choose ∈ Set.range (lapFn n)
      rw [← map_sub]
      have hmk : (Submodule.Quotient.mk (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn)
          (hc₀ N).choose) : PicR ℤ_[p] (T.levelGraph n)) =
          Submodule.Quotient.mk (hc₀ n).choose := by
        rw [← pushforwardPicR_mk, (hc₀ N).choose_spec, y.compat hn, (hc₀ n).choose_spec]
      rw [Submodule.Quotient.eq] at hmk
      change _ ∈ PrincipalDivisors ℤ_[p] (T.levelGraph n) at hmk
      have hmem : pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn) (hc₀ N).choose -
          (hc₀ n).choose ∈ LinearMap.range (laplacianOp ℤ_[p] (T.levelGraph n)) := by
        simpa only [principalDivisors_def] using hmk
      obtain ⟨b, hb⟩ := hmem
      exact ⟨eFn n b, by simp [lapFn, hb]⟩⟩
  refine ⟨z, PicZpLambda.ext (funext fun n ↦ ?_)⟩
  obtain ⟨b, hb⟩ := hz n 0
  change Submodule.Quotient.mk (z.val n) = y.val n
  rw [← (hc₀ n).choose_spec, Eq.comm, Submodule.Quotient.eq]
  have hmem : (hc₀ n).choose - z.val n ∈ LinearMap.range (laplacianOp ℤ_[p] (T.levelGraph n)) :=
    ⟨-(eFn n).symm b, (eFn n).injective (by
      rw [map_neg, map_sub]; simpa [lapFn] using congrArg (-·) hb)⟩
  simpa only [← principalDivisors_def] using hmem

private lemma exists_unramified_laplacian_preimage {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Finite X.E] (T : ZpVoltageTower p X)
    {z : ChainZpLambda T} (hz : chainToPicZpLambda T z = 0) :
    ∃ αU : T.UnrV → ℤ_[p]⟦X⟧, ∀ n : ℕ,
      laplacianOp ℤ_[p] (T.levelGraph n) ((chainPresentation T (Sum.elim αU 0)).val n) =
        z.val n := by
  classical
  let _ := Fintype.ofFinite X.E
  have hb₀ : ∀ n, ∃ b, laplacianOp ℤ_[p] (T.levelGraph n) b = z.val n := fun n ↦ by
    have hmk : (Submodule.Quotient.mk (z.val n) : PicR ℤ_[p] (T.levelGraph n)) = 0 :=
      congrFun (congrArg PicZpLambda.val hz) n
    rwa [Submodule.Quotient.mk_eq_zero, principalDivisors_def] at hmk
  let eFn := fun n ↦ Finsupp.linearEquivFunOnFinite ℤ_[p] ℤ_[p] (T.levelGraph n).V
  let lapFn := fun n ↦ (eFn n).toLinearMap ∘ₗ laplacianOp ℤ_[p] (T.levelGraph n) ∘ₗ
    (eFn n).symm.toLinearMap
  have hram_sum : ∀ {l : ℕ} (P : (T.levelGraph l).V → Prop) [DecidablePred P]
      (c : Chain0 ℤ_[p] (T.levelGraph l)) (_ : ∀ w, ¬P w → c w = 0),
      c = ∑ w ∈ Finset.univ.filter P, c w • Finsupp.single w 1 :=
    fun {l} P _ c hsupp ↦ Finsupp.ext fun w₀ ↦ by
      rw [← Finsupp.lapply_apply (R := ℤ_[p]) w₀,
        show (∑ w ∈ Finset.univ.filter P, c w • Finsupp.single w (1 : ℤ_[p])) w₀ =
          Finsupp.lapply (R := ℤ_[p]) w₀
            (∑ w ∈ Finset.univ.filter P, c w • Finsupp.single w 1) from rfl,
        map_sum, Finset.sum_eq_single w₀]
      · simp
      · intro w _ hne; simp [Finsupp.single_eq_of_ne' hne]
      · intro hnot
        have hc0 : c w₀ = 0 :=
          hsupp w₀ fun hw ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        simp [hc0]
  have hlap_unr : ∀ {k l : ℕ} (hkl : k ≤ l) (c : Chain0 ℤ_[p] (T.levelGraph l)),
      (∀ w, T.𝒢 w.base ≠ ⊥ → c w = 0) →
      pushforwardChain0R ℤ_[p] (T.levelTransitionCover hkl) (laplacianOp ℤ_[p] (T.levelGraph l) c) =
      laplacianOp ℤ_[p] (T.levelGraph k)
        (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hkl) c) :=
    fun hkl c hc ↦ by
      conv_lhs => rw [hram_sum (fun w ↦ T.𝒢 w.base = ⊥) c hc]
      conv_rhs => rw [hram_sum (fun w ↦ T.𝒢 w.base = ⊥) c hc]
      simp only [map_sum, map_smul, pushforwardChain0R_laplacianOp_single,
        pushforwardChain0R_single]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [T.levelTransitionCover_ramIdx_of_eq_bot hkl w (Finset.mem_filter.mp hw).2, Nat.cast_one,
        one_smul]
  obtain ⟨uSeq, huSeq⟩ := exists_chainZpLambda_of_compact_tower T
    (fun n N ↦ (⋂ (w : (T.levelGraph n).V) (_ : T.𝒢 w.base ≠ ⊥), {g | g w = 0}) ∩
      (⋂ w : (T.levelGraph n).V,
        {g | lapFn n g w - z.val n w ∈ Set.range fun x : ℤ_[p] ↦ (p : ℤ_[p]) ^ N * x}))
    (fun n N g ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mpr fun w ↦ by
      obtain ⟨x, hx⟩ := Set.mem_iInter.mp h2 w
      exact ⟨(p : ℤ_[p]) * x, by dsimp; rw [← mul_assoc, ← pow_succ]; exact hx⟩⟩)
    (fun n N ↦ IsClosed.inter
      (isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply w) continuous_const)
      (isClosed_iInter fun w ↦
        (isCompact_range (continuous_const.mul continuous_id)).isClosed.preimage
          (((continuous_apply w).comp (continuous_linearMap_pi (lapFn n))).sub continuous_const)))
    fun N ↦ by
      set n' := max N T.maxRamExp; set M := n' + N; have hn'M : n' ≤ M := Nat.le_add_right n' N
      let bUnr : Chain0 ℤ_[p] (T.levelGraph M) :=
        (eFn M).symm fun w ↦ if T.𝒢 w.base = ⊥ then (hb₀ M).choose w else 0
      let bRam : Chain0 ℤ_[p] (T.levelGraph M) :=
        (eFn M).symm fun w ↦ if T.𝒢 w.base = ⊥ then 0 else (hb₀ M).choose w
      have hb_sum : bUnr + bRam = (hb₀ M).choose := Finsupp.ext fun w ↦ by
        change (if T.𝒢 w.base = ⊥ then (hb₀ M).choose w else 0) +
          (if T.𝒢 w.base = ⊥ then 0 else (hb₀ M).choose w) = _; split_ifs <;> simp
      have hsupp_M : ∀ wM : (T.levelGraph M).V, T.𝒢 wM.base ≠ ⊥ → bUnr wM = 0 := fun wM hwM ↦ by
        change (if T.𝒢 wM.base = ⊥ then (hb₀ M).choose wM else 0) = 0; simp [hwM]
      have hlap_ram : pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn'M)
            (laplacianOp ℤ_[p] (T.levelGraph M) bRam) =
          ((p : ℤ_[p]) ^ N) • laplacianOp ℤ_[p] (T.levelGraph n')
            (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn'M) bRam) := by
        have hbR : bRam = ∑ w ∈ Finset.univ.filter (fun w : (T.levelGraph M).V ↦ T.𝒢 w.base ≠ ⊥),
            bRam w • Finsupp.single w 1 := hram_sum (fun w ↦ T.𝒢 w.base ≠ ⊥) bRam fun w h ↦ by
          change (if T.𝒢 w.base = ⊥ then (0 : ℤ_[p]) else (hb₀ M).choose w) = 0
          simp [not_not.mp h]
        rw [hbR]
        simp only [map_sum, map_smul, Finset.smul_sum, pushforwardChain0R_laplacianOp_single,
          pushforwardChain0R_single]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw_ne := (Finset.mem_filter.mp hw).2
        rw [T.levelTransitionCover_ramIdx_of_ne_bot hn'M w hw_ne
          ((T.ramExp_le_maxRamExp w.base hw_ne).trans (le_max_right N T.maxRamExp)),
          Nat.add_sub_cancel_left, Nat.cast_pow, smul_comm]
      refine ⟨pushforwardChain0R ℤ_[p]
        (T.levelTransitionCover ((le_max_left N T.maxRamExp).trans hn'M)) bUnr, fun n hn ↦ ?_⟩
      have hnn' : n ≤ n' := hn.trans (le_max_left N T.maxRamExp)
      rw [pushforwardChain0R_trans T hn ((le_max_left N T.maxRamExp).trans hn'M)]
      refine ⟨Set.mem_iInter₂.mpr fun w hw ↦ ?_, Set.mem_iInter.mpr fun w ↦ ?_⟩
      · change pushforwardChain0R ℤ_[p] _ bUnr w = 0; rw [pushforwardChain0R_apply]
        exact Finset.sum_eq_zero fun w' hw' ↦ hsupp_M w' <|
          ((levelTransitionCover_mapV_base T _ w').symm.trans
            (congrArg VoltageVertex.base (Finset.mem_filter.mp hw').2)).symm ▸ hw
      · have hsupp_n' : ∀ wn' : (T.levelGraph n').V, T.𝒢 wn'.base ≠ ⊥ →
            pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn'M) bUnr wn' = 0 := fun wn' hwn' ↦ by
          rw [pushforwardChain0R_apply]
          exact Finset.sum_eq_zero fun wM hwM ↦ hsupp_M wM <|
            ((levelTransitionCover_mapV_base T hn'M wM).symm.trans
              (congrArg VoltageVertex.base (Finset.mem_filter.mp hwM).2)).symm ▸ hwn'
        have heq_n : laplacianOp ℤ_[p] (T.levelGraph n)
              (pushforwardChain0R ℤ_[p] (T.levelTransitionCover (hnn'.trans hn'M)) bUnr) - z.val n =
            -((p : ℤ_[p]) ^ N) • pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnn')
              (laplacianOp ℤ_[p] (T.levelGraph n')
                (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn'M) bRam)) := by
          rw [← pushforwardChain0R_trans T hnn' hn'M bUnr, ← hlap_unr hnn' _ hsupp_n',
            ← hlap_unr hn'M bUnr hsupp_M, ← z.compat (hnn'.trans hn'M),
            ← pushforwardChain0R_trans T hnn' hn'M (z.val M), ← (hb₀ M).choose_spec,
            ← hb_sum, map_add, map_add, map_add, sub_add_cancel_left, hlap_ram, map_smul,
            neg_smul]
        refine ⟨-(pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnn')
          (laplacianOp ℤ_[p] (T.levelGraph n')
            (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hn'M) bRam)) w), ?_⟩
        simpa [lapFn, eFn, mul_neg] using
          (congrArg (fun c : Chain0 ℤ_[p] (T.levelGraph n) ↦ c w) heq_n).symm
  obtain ⟨Φ, hΦ⟩ := surjective_chainPresentation T uSeq
  let αU : T.UnrV → ℤ_[p]⟦X⟧ := fun u ↦ Φ (Sum.inl u)
  have huSeq_eq : chainPresentation T (Sum.elim αU 0) = uSeq := by
    rw [← hΦ, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, mem_ker_chainPresentation_iff]
    refine ⟨fun u ↦ by simp [αU], fun v ↦ ?_⟩
    set k := T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
    rw [show (Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧) - Φ) (Sum.inr v) = -Φ (Sum.inr v) by simp,
      dvd_neg, ← TauCeti.Iwasawa.levelCoordinate_eq_zero_iff (p_mem_maximalIdeal_padicInt p)]
    refine MonoidAlgebra.ext (Finsupp.ext fun σ ↦ ?_)
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      ← chainPresentation_val_ram_at_ramExp T Φ v σ, hΦ]
    have hmem := Set.mem_iInter.mp (huSeq k 0).1 (mkV T k v.1 σ)
    exact Set.mem_iInter.mp hmem ((T.mem_ramifiedFinset v.1).mp v.2)
  refine ⟨αU, fun n ↦ Finsupp.ext fun w ↦ ?_⟩
  rw [huSeq_eq, ← sub_eq_zero, ← PadicInt.ext_of_toZModPow]
  intro K; rw [map_zero]
  obtain ⟨x, hx⟩ := Set.mem_iInter.mp (huSeq n K).2 w
  have hx' : laplacianOp ℤ_[p] (T.levelGraph n) (uSeq.val n) w - z.val n w =
      ((p ^ K : ℕ) : ℤ_[p]) * x := by simpa [lapFn, eFn, Nat.cast_pow] using hx.symm
  rw [hx', map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private def picZpPresentation {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Finite X.E] (T : ZpVoltageTower p X) :
    (T.UnrV ⊕ T.RamV → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] PicZpLambda T :=
  (chainToPicZpLambda T).comp (chainPresentation T)

private lemma ker_picZpPresentation_eq_range {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) :
    LinearMap.ker (picZpPresentation T) = LinearMap.range (picZpRelMatrix T).mulVecLin := by
  ext Φ; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hΦ0
    obtain ⟨αU, hαU⟩ := exists_unramified_laplacian_preimage T hΦ0
    let Φ₁ := (picZpRelMatrix T).mulVecLin (Sum.elim αU 0)
    have hker : Φ - Φ₁ ∈ LinearMap.ker (chainPresentation T) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact ChainZpLambda.ext (funext fun n ↦
        (hαU n).symm.trans (laplacianOp_chainPresentation_unr T αU n))
    obtain ⟨hunr, hram⟩ := (mem_ker_chainPresentation_iff T (Φ - Φ₁)).mp hker
    let αR : T.RamV → ℤ_[p]⟦X⟧ := fun v ↦ (hram v).choose
    have hsplit : Sum.elim αU αR =
        Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧) + Sum.elim (0 : T.UnrV → ℤ_[p]⟦X⟧) αR := by
      ext (u | v) <;> simp
    refine ⟨Sum.elim αU αR, ?_⟩
    rw [hsplit, map_add]
    ext (u | v)
    · have h0 : ((picZpRelMatrix T).mulVecLin
          (Sum.elim (0 : T.UnrV → ℤ_[p]⟦X⟧) αR)) (Sum.inl u) = 0 := by
        simp [picZpRelMatrix, Matrix.fromBlocks_mulVec]
      have hu := hunr u; simp only [Pi.sub_apply] at hu
      rw [Pi.add_apply, show (picZpRelMatrix T).mulVecLin
        (Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧)) (Sum.inl u) = Φ₁ (Sum.inl u) from rfl,
        h0, add_zero, sub_eq_zero.mp hu]
    · have hd : ((picZpRelMatrix T).mulVecLin
          (Sum.elim (0 : T.UnrV → ℤ_[p]⟦X⟧) αR)) (Sum.inr v) = (Φ - Φ₁) (Sum.inr v) := by
        simp only [picZpRelMatrix, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
          Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add, Sum.elim_inr,
          Matrix.mulVec_diagonal]
        exact (hram v).choose_spec.symm
      rw [Pi.add_apply, show (picZpRelMatrix T).mulVecLin
        (Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧)) (Sum.inr v) = Φ₁ (Sum.inr v) from rfl,
        hd, Pi.sub_apply, add_sub_cancel]
  · rintro ⟨α, rfl⟩
    let αU : T.UnrV → ℤ_[p]⟦X⟧ := fun u ↦ α (Sum.inl u)
    let αR : T.RamV → ℤ_[p]⟦X⟧ := fun v ↦ α (Sum.inr v)
    have hsplit : α = Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧) +
        Sum.elim (0 : T.UnrV → ℤ_[p]⟦X⟧) αR := by ext (u | v) <;> simp [αU, αR]
    rw [hsplit, map_add, map_add]
    have h1 : picZpPresentation T ((picZpRelMatrix T).mulVecLin
        (Sum.elim αU (0 : T.RamV → ℤ_[p]⟦X⟧))) = 0 :=
      PicZpLambda.ext (funext fun n ↦ by
        change Submodule.Quotient.mk ((chainPresentation T _).val n) = 0
        rw [← laplacianOp_chainPresentation_unr, Submodule.Quotient.mk_eq_zero,
          principalDivisors_def]
        exact ⟨_, rfl⟩)
    have h2 : chainPresentation T ((picZpRelMatrix T).mulVecLin
        (Sum.elim (0 : T.UnrV → ℤ_[p]⟦X⟧) αR)) = 0 := by
      rw [← LinearMap.mem_ker, mem_ker_chainPresentation_iff]
      refine ⟨fun u ↦ by simp [picZpRelMatrix, Matrix.fromBlocks_mulVec], fun v ↦ ?_⟩
      simp only [picZpRelMatrix, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add, Sum.elim_inr,
        Matrix.mulVec_diagonal]
      exact dvd_mul_right _ _
    change picZpPresentation T _ + chainToPicZpLambda T (chainPresentation T _) = 0
    rw [h1, h2, map_zero, add_zero]

private lemma det_picZpRelMatrix {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X) :
    (picZpRelMatrix T).det =
      T.unramifiedPowerSeries *
        ∏ v ∈ T.ramifiedFinset.attach,
          ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
            p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) - 1) := by
  rw [picZpRelMatrix, Matrix.det_fromBlocks_zero₁₂, T.unramifiedPowerSeries_def,
    Matrix.det_diagonal]; rfl

private lemma one_add_X_pow_sub_one_ne_zero (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ k - 1) ≠ 0 := by
  rw [show ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ k - 1) =
      ((((1 + Polynomial.X : ℤ_[p][X]) ^ p ^ k - 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) by simp,
    ne_eq, Polynomial.coe_eq_zero_iff]
  exact (TauCeti.Polynomial.monic_one_add_X_pow_sub_one (pow_ne_zero k hp.out.ne_zero)).ne_zero

private lemma isTorsion_and_charIdeal_PicZpLambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    Module.Finite ℤ_[p]⟦X⟧ (PicZpLambda T) ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ (PicZpLambda T) ∧
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (PicZpLambda T) =
        Ideal.span {(picZpRelMatrix T).det} := by
  classical
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hπ_surj0 : Function.Surjective (picZpPresentation T) :=
    (surjective_chainToPicZpLambda T).comp (surjective_chainPresentation T)
  have hfin : Module.Finite ℤ_[p]⟦X⟧ (PicZpLambda T) :=
    Module.Finite.of_surjective (picZpPresentation T) hπ_surj0
  let ι := T.UnrV ⊕ T.RamV; set t := Fintype.card ι; let eFin : ι ≃ Fin t := Fintype.equivFin ι
  let eMod : (Fin t → ℤ_[p]⟦X⟧) ≃ₗ[ℤ_[p]⟦X⟧] (ι → ℤ_[p]⟦X⟧) :=
    LinearEquiv.funCongrLeft ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ eFin
  let Mfin : Matrix (Fin t) (Fin t) ℤ_[p]⟦X⟧ := (picZpRelMatrix T).submatrix eFin.symm eFin.symm
  let Φfin : (Fin t → ℤ_[p]⟦X⟧) →ₗ[ℤ_[p]⟦X⟧] (Fin t → ℤ_[p]⟦X⟧) := Matrix.toLin' Mfin
  have hΦdet : LinearMap.det Φfin = (picZpRelMatrix T).det :=
    (LinearMap.det_toLin' Mfin).trans (Matrix.det_submatrix_equiv_self eFin.symm _)
  have hdet_ne : (picZpRelMatrix T).det ≠ 0 := by
    rw [det_picZpRelMatrix]
    exact mul_ne_zero (T.unramifiedPowerSeries_ne_zero hX hConn)
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ one_add_X_pow_sub_one_ne_zero p _)
  have hΦ_inj : Function.Injective Φfin := fun x y hxy ↦ by
    have hdet_nz : Mfin.det ≠ 0 := by rw [← LinearMap.det_toLin' Mfin]; exact hΦdet.trans_ne hdet_ne
    have hM0 : Mfin *ᵥ (x - y) = 0 := by
      simpa [Φfin, Matrix.toLin'_apply, Matrix.mulVec_sub] using congrArg (· - Φfin y) hxy
    have hadj := congrArg (Mfin.adjugate *ᵥ ·) hM0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    exact sub_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_left hdet_nz)
  have heMod_mul : ∀ x : Fin t → ℤ_[p]⟦X⟧,
      eMod (Φfin x) = (picZpRelMatrix T).mulVecLin (eMod x) := fun x ↦ funext fun i ↦ by
    change (Mfin *ᵥ x) (eFin i) = ∑ j : ι, picZpRelMatrix T i j * x (eFin j)
    simp only [Mfin, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, eFin.symm_apply_apply]
    simpa [eMod, LinearEquiv.funCongrLeft] using
      eFin.symm.sum_comp fun k ↦ picZpRelMatrix T i k * x (eFin k)
  have hexact : Function.Exact Φfin ((picZpPresentation T).comp eMod.toLinearMap) := by
    rw [LinearMap.exact_iff]; ext x; constructor
    · intro hx
      have hkx : eMod x ∈ LinearMap.ker (picZpPresentation T) := hx
      rw [ker_picZpPresentation_eq_range, LinearMap.mem_range] at hkx
      obtain ⟨y, hy⟩ := hkx
      exact ⟨eMod.symm y, eMod.injective (by rw [heMod_mul, eMod.apply_symm_apply, hy])⟩
    · rintro ⟨y, rfl⟩
      change eMod (Φfin y) ∈ LinearMap.ker (picZpPresentation T)
      rw [heMod_mul y, ker_picZpPresentation_eq_range]; exact ⟨eMod y, rfl⟩
  obtain ⟨htors, -, hchar⟩ :=
    TauCeti.Iwasawa.isTorsion_and_fittingIdeal_zero_eq_charIdeal_of_square_free_resolution
      hΦ_inj hexact (hπ_surj0.comp eMod.surjective)
  rw [hΦdet] at hchar; exact ⟨hfin, htors, hchar⟩

end SquareResolution

/-! ### §3. The Iwasawa Main Conjecture and Algebraic $(\mu, \lambda)$-Invariants -/

section MainConjectureAndInvariants

/-- For a finite connected base graph `X` and branched $\mathbb{Z}_p$-tower `T` whose layers `X_n`
are all connected, $\mathrm{Pic}^0_\Lambda$ is finitely generated over
$\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem module_finite_Pic0Lambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    Module.Finite ℤ_[p]⟦X⟧ (Pic0Lambda T) := by
  classical
  let _ := Fintype.ofFinite X.V; let _ := Fintype.ofFinite X.E
  have ⟨_, _, _⟩ := isTorsion_and_charIdeal_PicZpLambda T hX hConn
  have : IsNoetherian ℤ_[p]⟦X⟧ (PicZpLambda T) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ_[p]⟦X⟧ (PicZpLambda T)
  exact Module.Finite.of_injective (pic0LambdaToPicZpLambda T)
    (injective_pic0LambdaToPicZpLambda T hConn)

/-- For a finite connected base graph `X` and branched $\mathbb{Z}_p$-tower `T` whose layers `X_n`
are all connected, $\mathrm{Pic}^0_\Lambda$ is a torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-module. -/
theorem isTorsion_Pic0Lambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (Pic0Lambda T) := by
  classical
  let _ := Fintype.ofFinite X.V; let _ := Fintype.ofFinite X.E
  have ⟨_, htors, _⟩ := isTorsion_and_charIdeal_PicZpLambda T hX hConn
  intro x; obtain ⟨r, hr⟩ := htors (x := pic0LambdaToPicZpLambda T x)
  refine ⟨r, injective_pic0LambdaToPicZpLambda T hConn ?_⟩
  change pic0LambdaToPicZpLambda T (r.1 • x) = pic0LambdaToPicZpLambda T 0
  rw [map_smul, map_zero]; exact hr

/-- Single-generator form of the characteristic-ideal factorization for $\mathrm{Pic}^0_\Lambda$
over $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem main_conjecture_single {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (Pic0Lambda T) *
        Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} =
      Ideal.span {T.unramifiedPowerSeries *
        ∏ v ∈ T.ramifiedFinset.attach,
          ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
            (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)) - 1)} := by
  have ⟨_, htors, hcharZp⟩ := isTorsion_and_charIdeal_PicZpLambda T hX hConn
  have hexact := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact htors
    (exact_pic0Lambda_degPicZpLambda T hConn)
    (injective_pic0LambdaToPicZpLambda T hConn)
    (surjective_degPicZpLambda T hX)
  have hquotX :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_padicPowerSeries_quotient_X p).2.2.1
  rw [← hquotX, ← hexact, hcharZp, det_picZpRelMatrix]

/-- Characteristic-ideal factorization for $\mathrm{Pic}^0_\Lambda$ of a connected branched
$\mathbb{Z}_p$-tower of finite graphs:
$\mathrm{char}_{\mathbb{Z}_p\llbracket X \rrbracket}(\mathrm{Pic}^0_\Lambda) \cdot (X) =
(g(X)) \cdot \prod_{v \in V^{\mathrm{ram}}} ((1 + X)^{p^{k_v}} - 1)$. -/
theorem main_conjecture {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (Pic0Lambda T) *
        Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)} =
      Ideal.span {T.unramifiedPowerSeries} *
        ∏ v ∈ T.ramifiedFinset.attach,
          Ideal.span {(1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
            (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)) - 1} := by
  rw [main_conjecture_single T hX hConn, ← Ideal.span_singleton_mul_span_singleton]
  congr 1; generalize T.ramifiedFinset.attach = s
  induction s using Finset.cons_induction with
  | empty => simp [Ideal.one_eq_top]
  | cons _ _ _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, ← Ideal.span_singleton_mul_span_singleton, ih]

private lemma seriesMu_and_seriesLambda_one_add_X_pow_sub_one (p : ℕ) [hp : Fact p.Prime]
    (k : ℕ) :
    TauCeti.Iwasawa.seriesMu ℤ_[p] ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ k - 1) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[p] ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ k - 1) =
        p ^ k := by
  set P : ℤ_[p][X] := (1 + Polynomial.X) ^ p ^ k - 1
  have hdist : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
    TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one hp.out
      (p_mem_maximalIdeal_padicInt p) k
  have hmonic : P.Monic :=
    TauCeti.Polynomial.monic_one_add_X_pow_sub_one (pow_ne_zero k hp.out.ne_zero)
  rw [show ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ k - 1) = (P : ℤ_[p]⟦X⟧) by simp [P]]
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Iwasawa.seriesMu_def]
    exact TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hmonic
        (hle (Ideal.mem_span_singleton_self _))
  · rw [TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.lambdaInvariant_def,
      show (P : ℤ_[p]⟦X⟧) = PowerSeries.C ((p : ℤ_[p]) ^ 0) * ((1 : (ℤ_[p]⟦X⟧)ˣ) : ℤ_[p]⟦X⟧) *
        (P : ℤ_[p]⟦X⟧) by simp,
      TauCeti.Iwasawa.charPoly_quotient_span_singleton_eq_of_weierstrass
        PadicInt.irreducible_p hdist]
    exact TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one (p ^ k)

private lemma invariants_Pic0Lambda_aux {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] (Pic0Lambda T) =
        TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Pic0Lambda T) + 1 =
        T.unramifiedPowerSeries.lambdaInvariant +
          ∑ v ∈ T.ramifiedFinset.attach,
            p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) := by
  have ⟨_, htors, hcharZp⟩ := isTorsion_and_charIdeal_PicZpLambda T hX hConn
  have hdet_ne : (picZpRelMatrix T).det ≠ 0 := by
    rw [det_picZpRelMatrix]
    exact mul_ne_zero (T.unramifiedPowerSeries_ne_zero hX hConn)
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ one_add_X_pow_sub_one_ne_zero p _)
  have hinvZp :
      TauCeti.Iwasawa.muInvariant ℤ_[p] (PicZpLambda T) =
        TauCeti.Iwasawa.seriesMu ℤ_[p] (picZpRelMatrix T).det ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (PicZpLambda T) =
        TauCeti.Iwasawa.seriesLambda ℤ_[p] (picZpRelMatrix T).det := by
    have h1 := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly PadicInt.irreducible_p htors
    have h2 :=
      TauCeti.Iwasawa.span_eq_span_C_pow_seriesMu_mul_charPoly PadicInt.irreducible_p hdet_ne
    rw [hcharZp, h2, map_pow] at h1
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h1
    set Q := (TauCeti.Iwasawa.charPoly ℤ_[p]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(picZpRelMatrix T).det}) : ℤ_[p]⟦X⟧)
    have heq : PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.seriesMu ℤ_[p] (picZpRelMatrix T).det) *
          ((1 : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) * Q =
        PowerSeries.C ((p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] (PicZpLambda T)) *
          ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) *
          (TauCeti.Iwasawa.charPoly ℤ_[p] (PicZpLambda T) : ℤ_[p]⟦X⟧) := by
      have hu' : (PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.seriesMu ℤ_[p]
          (picZpRelMatrix T).det * Q * (u : ℤ_[p]⟦X⟧)) * ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) =
          (PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] (PicZpLambda T) *
            (TauCeti.Iwasawa.charPoly ℤ_[p] (PicZpLambda T) : ℤ_[p]⟦X⟧)) *
          ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) := congrArg (· * ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧)) hu
      have hu_inv : (u : ℤ_[p]⟦X⟧) * ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) = 1 := Units.mul_inv u
      rw [map_pow, map_pow, Units.val_one, mul_one]
      calc PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.seriesMu ℤ_[p] (picZpRelMatrix T).det * Q
        _ = PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.seriesMu ℤ_[p] (picZpRelMatrix T).det *
              Q * ((u : ℤ_[p]⟦X⟧) * ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧)) := by rw [hu_inv, mul_one]
        _ = (PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.seriesMu ℤ_[p] (picZpRelMatrix T).det *
              Q * (u : ℤ_[p]⟦X⟧)) * ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) := by ring
        _ = (PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] (PicZpLambda T) *
              (TauCeti.Iwasawa.charPoly ℤ_[p] (PicZpLambda T) : ℤ_[p]⟦X⟧)) *
              ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) := hu'
        _ = PowerSeries.C (p : ℤ_[p]) ^ TauCeti.Iwasawa.muInvariant ℤ_[p] (PicZpLambda T) *
              ((u⁻¹ : ℤ_[p]⟦X⟧ˣ) : ℤ_[p]⟦X⟧) *
              (TauCeti.Iwasawa.charPoly ℤ_[p] (PicZpLambda T) : ℤ_[p]⟦X⟧) := by ring
    have hinj := (PowerSeries.C_pow_mul_unit_mul_inj PadicInt.irreducible_p
      TauCeti.Iwasawa.isDistinguishedAt_charPoly TauCeti.Iwasawa.isDistinguishedAt_charPoly).mp heq
    refine ⟨hinj.1.symm, ?_⟩
    rw [TauCeti.Iwasawa.seriesLambda_def, TauCeti.Iwasawa.lambdaInvariant_def,
      TauCeti.Iwasawa.lambdaInvariant_def, hinj.2.2]
  have hX_eq : (PowerSeries.X : ℤ_[p]⟦X⟧) = (1 + PowerSeries.X) ^ p ^ 0 - 1 := by ring
  have hμX : TauCeti.Iwasawa.muInvariant ℤ_[p]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) = 0 := by
    rw [← TauCeti.Iwasawa.seriesMu_def, hX_eq]
    exact (seriesMu_and_seriesLambda_one_add_X_pow_sub_one p 0).1
  have hlamX : TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}) = 1 := by
    rw [← TauCeti.Iwasawa.seriesLambda_def, hX_eq,
      (seriesMu_and_seriesLambda_one_add_X_pow_sub_one p 0).2, pow_zero]
  have hprod :
      TauCeti.Iwasawa.seriesMu ℤ_[p] (∏ v ∈ T.ramifiedFinset.attach,
        ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
          p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) - 1)) = 0 ∧
      TauCeti.Iwasawa.seriesLambda ℤ_[p] (∏ v ∈ T.ramifiedFinset.attach,
        ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
          p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) - 1)) =
        ∑ v ∈ T.ramifiedFinset.attach, p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) := by
    generalize T.ramifiedFinset.attach = s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      have hne1 := one_add_X_pow_sub_one_ne_zero p
        (T.ramExp a.1 ((T.mem_ramifiedFinset a.1).mp a.2))
      have hne2 : (∏ v ∈ s, ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^
          p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) - 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ one_add_X_pow_sub_one_ne_zero p _
      rw [Finset.prod_cons, Finset.sum_cons,
        TauCeti.Iwasawa.seriesMu_mul hne1 hne2, TauCeti.Iwasawa.seriesLambda_mul hne1 hne2,
        (seriesMu_and_seriesLambda_one_add_X_pow_sub_one p _).1,
        (seriesMu_and_seriesLambda_one_add_X_pow_sub_one p _).2, ih.1, ih.2, add_zero]
      exact ⟨rfl, rfl⟩
  have hμ_ex := TauCeti.Iwasawa.muInvariant_eq_add_of_exact (O := ℤ_[p]) htors
    (exact_pic0Lambda_degPicZpLambda T hConn) (injective_pic0LambdaToPicZpLambda T hConn)
    (surjective_degPicZpLambda T hX)
  have hlam_ex := TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact (O := ℤ_[p]) htors
    (exact_pic0Lambda_degPicZpLambda T hConn) (injective_pic0LambdaToPicZpLambda T hConn)
    (surjective_degPicZpLambda T hX)
  rw [hμX, add_zero, hinvZp.1, det_picZpRelMatrix, TauCeti.Iwasawa.seriesMu_mul
    (T.unramifiedPowerSeries_ne_zero hX hConn)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ one_add_X_pow_sub_one_ne_zero p _),
    hprod.1, add_zero] at hμ_ex
  rw [hlamX, hinvZp.2, det_picZpRelMatrix, TauCeti.Iwasawa.seriesLambda_mul
    (T.unramifiedPowerSeries_ne_zero hX hConn)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ one_add_X_pow_sub_one_ne_zero p _),
    TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant, hprod.2] at hlam_ex
  exact ⟨hμ_ex.symm, hlam_ex.symm⟩

/-- Equality $\mu(\mathrm{Pic}^0_\Lambda) = \mu(g(X))$ between the algebraic Iwasawa
$\mu$-invariant of $\mathrm{Pic}^0_\Lambda$ and the $\mu$-invariant of the unramified power series
$g(X)$. -/
theorem mu_Pic0Lambda_eq {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    TauCeti.Iwasawa.muInvariant ℤ_[p] (Pic0Lambda T) =
      TauCeti.Iwasawa.seriesMu ℤ_[p] T.unramifiedPowerSeries :=
  (invariants_Pic0Lambda_aux T hX hConn).1

/-- Coerced `ℕ∞` form of $\mu(\mathrm{Pic}^0_\Lambda) = \mu_{\mathrm{unr}}$ via
`PowerSeries.muInvariant`. -/
theorem mu_Pic0Lambda_coe_eq {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    (TauCeti.Iwasawa.muInvariant ℤ_[p] (Pic0Lambda T) : ℕ∞) =
      T.unramifiedPowerSeries.muInvariant := by
  rw [mu_Pic0Lambda_eq T hX hConn,
    TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant
      (T.unramifiedPowerSeries_ne_zero hX hConn)]

/-- Algebraic Iwasawa $\lambda$-invariant formula for $\mathrm{Pic}^0_\Lambda$:
$\lambda(\mathrm{Pic}^0_\Lambda) = -1 + \lambda_{\mathrm{unr}} +
\sum_{v \in V^{\mathrm{ram}}} p^{k_v}$. -/
theorem lambda_algebraic {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Pic0Lambda T) : ℤ) =
      -1 + (T.unramifiedPowerSeries.lambdaInvariant : ℤ) +
        ∑ v ∈ T.ramifiedFinset.attach,
          (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) := by
  have hcast := congrArg (Nat.cast : ℕ → ℤ) (invariants_Pic0Lambda_aux T hX hConn).2
  push_cast at hcast; linarith

/-- Finset $\{v \in V^{\mathrm{ram}} : k_v = j\}$ of ramified vertices of ramification exponent
$j$. -/
def ZpVoltageTower.ramifiedLevelFinset {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) (j : ℕ) : Finset X.V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j

@[simp] theorem ZpVoltageTower.mem_ramifiedLevelFinset {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) (j : ℕ) (v : X.V) :
    v ∈ T.ramifiedLevelFinset j ↔ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j := by
  unfold ZpVoltageTower.ramifiedLevelFinset
  classical
  simp

/-- Level-grouped algebraic $\lambda$-invariant formula for $\mathrm{Pic}^0_\Lambda$:
$\lambda(\mathrm{Pic}^0_\Lambda) = -1 + \lambda_{\mathrm{unr}} +
\sum_{j = 0}^{n_1} p^j \cdot |\{v \in V^{\mathrm{ram}} : k_v = j\}|$. -/
theorem lambda_algebraic_by_level {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] [DecidableEq X.V] (T : ZpVoltageTower p X)
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Pic0Lambda T) : ℤ) =
      -1 + (T.unramifiedPowerSeries.lambdaInvariant : ℤ) +
        ∑ j ∈ Finset.range (T.maxRamExp + 1),
          (p ^ j : ℤ) * ((T.ramifiedLevelFinset j).card : ℤ) := by
  rw [lambda_algebraic T hX hConn]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to fun v _ ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (T.ramExp_le_maxRamExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2
  refine Finset.card_bij (fun (v : T.RamV) _ ↦ v.1)
    (fun v hv ↦ (T.mem_ramifiedLevelFinset j v.1).mpr
      ⟨(T.mem_ramifiedFinset v.1).mp v.2, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ let ⟨h1, h2⟩ := (T.mem_ramifiedLevelFinset j w).mp hw
      ⟨⟨w, (T.mem_ramifiedFinset w).mpr h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h2⟩,
        rfl⟩)

end MainConjectureAndInvariants

end
end Papers.arxiv_2508_07373
