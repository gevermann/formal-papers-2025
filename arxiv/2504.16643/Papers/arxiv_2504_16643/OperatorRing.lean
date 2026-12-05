module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16643.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

/-!
# Ring of Multiple Rota–Baxter Operators and Module Equivalences

This module constructs the unital associative operator ring
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ associated to a multiple Rota–Baxter $k$-algebra
$(R, P_\Omega)$ under standard Lean axioms, and establishes the equivalences between multiple
Rota–Baxter modules over $(R, P_\Omega)$ and modules over $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$,
together with the correspondence between left ideals of $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$
and operator-invariant left $R$-submodules.

## Main declarations

- `FreeProdRel`, `FreeProductOpAlg`, `FreeProductOpAlg.inl`, `FreeProductOpAlg.inr`,
  `FreeProductOpAlg.qVar`, `FreeProductOpAlg.lift`, `FreeProductOpAlg.hom_ext`,
  `FreeProductOpAlg.liftEquiv`: unital $k$-algebra coproduct
  $k\langle R, k\langle Q_\Omega\rangle\rangle$.
- `MRBOperatorRel`, `MRBOperatorRing`, `MRBOperatorRing.ofRing`, `MRBOperatorRing.qVar`,
  `MRBOperatorRing.rel_eq_zero`, `MRBOperatorRing.ofRing_apply_mul_qVar`,
  `MRBOperatorRing.liftAlgHom`, `MRBOperatorRing.algHom_ext`, `MRBOperatorRing.liftEquiv`,
  `MRBOperatorRing.induction_on`, `MRBOperatorRing.augmentation`,
  `MRBOperatorRing.ofRing_injective`: ring of multiple Rota–Baxter operators
  $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, universal property, induction principle, and
  injective ring embedding $R \hookrightarrow R_{\mathrm{MRB}}\langle Q_\Omega\rangle$.
- `MRBOperatorRing.barOp`, `MRBOperatorRing.isLeftMRBModule_barOp`,
  `MRBOperatorRing.isLeftMRBSubmodule_restrictScalars`,
  `MRBOperatorRing.idealOfLeftMRBSubmodule`,
  `MRBOperatorRing.leftIdealOrderIsoLeftMRBSubmodule`, `MRBOperatorRing.evalOneEquiv`: canonical
  self left $(R, P_\Omega)$-module structure on $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$, order
  isomorphism between left ideals and operator-invariant left $R$-submodules, and universal
  rank-$1$ free property.
- `IsLeftMRBModule.toOperatorEndAlgHom`, `IsLeftMRBModule.toOperatorRingModule`,
  `operatorFromRing`, `isLeftMRBModule_operatorFromRing`, `leftMRBHomEquivOperatorLinearMap`:
  equivalence between left $(R, P_\Omega)$-modules and left
  $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-modules on objects and morphisms.
- `IsRightMRBModule.toOperatorEndOpAlgHom`, `IsRightMRBModule.toOperatorRingOpModule`,
  `rightOperatorFromRing`, `isRightMRBModule_rightOperatorFromRing`,
  `rightMRBHomEquivOperatorLinearMap`: symmetric equivalence between right $(R, P_\Omega)$-modules
  and right $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-modules.
- `benchmarkOperatorRing_noncomm`, `benchmarkOperatorRing_qVar_false_ne_true`,
  `benchmarkOperatorRing_qVar_false_ne_zero`: non-commutative multi-operator intended-domain
  realizations on `benchmarkOp1`.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 3.2):
  - Definition 3.6 (lines 1053–1064): `FreeProductOpAlg`, `MRBOperatorRel`, `MRBOperatorRing`,
    `MRBOperatorRing.ofRing`, `MRBOperatorRing.qVar`, `MRBOperatorRing.rel_eq_zero`,
    `MRBOperatorRing.ofRing_apply_mul_qVar`, `MRBOperatorRing.liftAlgHom`.
  - Proposition 3.7(a, b) (`\label{F}`, lines 1067–1140): `IsLeftMRBModule.toOperatorEndAlgHom`,
    `IsLeftMRBModule.toOperatorRingModule`, `operatorFromRing`,
    `isLeftMRBModule_operatorFromRing`, `leftMRBHomEquivOperatorLinearMap`,
    `IsRightMRBModule.toOperatorEndOpAlgHom`, `IsRightMRBModule.toOperatorRingOpModule`,
    `rightOperatorFromRing`, `isRightMRBModule_rightOperatorFromRing`,
    `rightMRBHomEquivOperatorLinearMap`.
  - Proposition 3.7, final left-ideal remark (line 1141): `MRBOperatorRing.barOp`,
    `MRBOperatorRing.isLeftMRBModule_barOp`, `MRBOperatorRing.isLeftMRBSubmodule_restrictScalars`,
    `MRBOperatorRing.idealOfLeftMRBSubmodule`, `MRBOperatorRing.leftIdealOrderIsoLeftMRBSubmodule`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16643

/-! ### Unital $k$-algebra coproduct $k\langle R, k\langle Q_\Omega\rangle\rangle$ -/

section FreeProductOpAlg

/-- Defining relation on `FreeAlgebra k (R ⊕ Ω)` presenting the unital $k$-algebra free product
$k\langle R, k\langle Q_\Omega\rangle\rangle$ of $R$ with $k\langle Q_\Omega\rangle$. -/
inductive FreeProdRel (k R Ω : Type*) [CommRing k] [Ring R] [Algebra k R] :
    FreeAlgebra k (R ⊕ Ω) → FreeAlgebra k (R ⊕ Ω) → Prop
  /-- Preservation of the multiplicative identity of $R$. -/
  | one : FreeProdRel k R Ω (FreeAlgebra.ι k (Sum.inl 1)) 1
  /-- Preservation of addition in $R$. -/
  | add (r s : R) : FreeProdRel k R Ω (FreeAlgebra.ι k (Sum.inl (r + s)))
      (FreeAlgebra.ι k (Sum.inl r) + FreeAlgebra.ι k (Sum.inl s))
  /-- Preservation of multiplication in $R$. -/
  | mul (r s : R) : FreeProdRel k R Ω (FreeAlgebra.ι k (Sum.inl (r * s)))
      (FreeAlgebra.ι k (Sum.inl r) * FreeAlgebra.ι k (Sum.inl s))
  /-- Compatibility with `algebraMap k R`. -/
  | algebraMap (c : k) : FreeProdRel k R Ω (FreeAlgebra.ι k (Sum.inl (algebraMap k R c)))
      (algebraMap k (FreeAlgebra k (R ⊕ Ω)) c)

/-- Unital $k$-algebra free product $k\langle R, k\langle Q_\Omega\rangle\rangle$ of $R$ and the
free $k$-algebra $k\langle Q_\Omega\rangle$ on $\Omega$-indexed formal operator variables. -/
abbrev FreeProductOpAlg (k R Ω : Type*) [CommRing k] [Ring R] [Algebra k R] : Type _ :=
  RingQuot (FreeProdRel k R Ω)

namespace FreeProductOpAlg

variable {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Canonical quotient $k$-algebra projection onto `FreeProductOpAlg k R Ω`. -/
def mkAlgHom : FreeAlgebra k (R ⊕ Ω) →ₐ[k] FreeProductOpAlg k R Ω :=
  RingQuot.mkAlgHom k (FreeProdRel k R Ω)

/-- Canonical $k$-algebra inclusion $R \to k\langle R, k\langle Q_\Omega\rangle\rangle$. -/
def inl : R →ₐ[k] FreeProductOpAlg k R Ω where
  toFun r := mkAlgHom (FreeAlgebra.ι k (Sum.inl r))
  map_one' := by
    simpa only [mkAlgHom, map_one] using
      RingQuot.mkAlgHom_rel k (FreeProdRel.one (k := k) (R := R) (Ω := Ω))
  map_mul' r s := by
    simpa only [mkAlgHom, map_mul] using
      RingQuot.mkAlgHom_rel k (FreeProdRel.mul (k := k) (Ω := Ω) r s)
  map_zero' := by
    simpa only [mkAlgHom, map_zero] using
      RingQuot.mkAlgHom_rel k (FreeProdRel.algebraMap (R := R) (Ω := Ω) (0 : k))
  map_add' r s := by
    simpa only [mkAlgHom, map_add] using
      RingQuot.mkAlgHom_rel k (FreeProdRel.add (k := k) (Ω := Ω) r s)
  commutes' c := by
    simpa only [mkAlgHom, AlgHom.commutes] using
      RingQuot.mkAlgHom_rel k (FreeProdRel.algebraMap (R := R) (Ω := Ω) c)

/-- Canonical $k$-algebra inclusion
$k\langle Q_\Omega\rangle \to k\langle R, k\langle Q_\Omega\rangle\rangle$. -/
def inr : FreeAlgebra k Ω →ₐ[k] FreeProductOpAlg k R Ω :=
  FreeAlgebra.lift k fun ω ↦ mkAlgHom (FreeAlgebra.ι k (Sum.inr ω))

/-- The $\omega$-th formal operator variable $Q_\omega$ in `FreeProductOpAlg k R Ω`. -/
def qVar (ω : Ω) : FreeProductOpAlg k R Ω := inr (FreeAlgebra.ι k ω)

lemma qVar_def (ω : Ω) : qVar (k := k) (R := R) ω = inr (FreeAlgebra.ι k ω) := rfl
lemma mkAlgHom_ι_inl (r : R) : mkAlgHom (FreeAlgebra.ι k (Sum.inl r)) = inl (Ω := Ω) r := rfl
lemma mkAlgHom_ι_inr (ω : Ω) :
    mkAlgHom (FreeAlgebra.ι k (Sum.inr ω)) = qVar (k := k) (R := R) ω := by
  simp only [qVar, inr, FreeAlgebra.lift_ι_apply]

section Universal

variable {B : Type*} [Semiring B] [Algebra k B]

/-- Universal coproduct $k$-algebra morphism out of `FreeProductOpAlg k R Ω`. -/
def lift (f : R →ₐ[k] B) (g : FreeAlgebra k Ω →ₐ[k] B) : FreeProductOpAlg k R Ω →ₐ[k] B :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (Sum.elim f (g ∘ FreeAlgebra.ι k)), by
      rintro _ _ (_ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨c⟩) <;> simp [map_add, map_mul, AlgHom.commutes]⟩

@[simp, grind =]
lemma lift_inl (f : R →ₐ[k] B) (g : FreeAlgebra k Ω →ₐ[k] B) (r : R) : lift f g (inl r) = f r := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k (FreeProdRel k R Ω) _) = f r
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

@[simp, grind =]
lemma lift_comp_inl (f : R →ₐ[k] B) (g : FreeAlgebra k Ω →ₐ[k] B) : (lift f g).comp inl = f := by
  ext r; exact lift_inl f g r

@[simp, grind =]
lemma lift_qVar (f : R →ₐ[k] B) (g : FreeAlgebra k Ω →ₐ[k] B) (ω : Ω) :
    lift f g (qVar ω) = g (FreeAlgebra.ι k ω) := by
  rw [← mkAlgHom_ι_inr]
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k (FreeProdRel k R Ω) _) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
    Function.comp_apply]

@[simp, grind =]
lemma lift_comp_inr (f : R →ₐ[k] B) (g : FreeAlgebra k Ω →ₐ[k] B) : (lift f g).comp inr = g := by
  apply FreeAlgebra.hom_ext; ext ω
  simpa only [Function.comp_apply, AlgHom.comp_apply, ← qVar_def] using lift_qVar f g ω

@[simp, grind =]
lemma lift_inr (f : R →ₐ[k] B) (g : FreeAlgebra k Ω →ₐ[k] B) (x : FreeAlgebra k Ω) :
    lift f g (inr x) = g x := AlgHom.congr_fun (lift_comp_inr f g) x

/-- Two $k$-algebra homomorphisms out of `FreeProductOpAlg k R Ω` coincide if their compositions
with `inl` and `inr` agree. -/
@[ext]
theorem hom_ext {φ ψ : FreeProductOpAlg k R Ω →ₐ[k] B}
    (hinl : φ.comp inl = ψ.comp inl) (hinr : φ.comp inr = ψ.comp inr) : φ = ψ := by
  apply RingQuot.ringQuot_ext' k; apply FreeAlgebra.hom_ext; ext (r | ω)
  · exact AlgHom.congr_fun hinl r
  · simp only [Function.comp_apply, AlgHom.comp_apply]
    change φ (mkAlgHom (FreeAlgebra.ι k (Sum.inr ω))) = ψ (mkAlgHom (FreeAlgebra.ι k (Sum.inr ω)))
    rw [mkAlgHom_ι_inr, qVar_def]; exact AlgHom.congr_fun hinr (FreeAlgebra.ι k ω)

/-- Pointwise extensionality for $k$-algebra homomorphisms out of `FreeProductOpAlg k R Ω`. -/
theorem hom_ext_qVar {φ ψ : FreeProductOpAlg k R Ω →ₐ[k] B}
    (hinl : ∀ r : R, φ (inl r) = ψ (inl r)) (hq : ∀ ω : Ω, φ (qVar ω) = ψ (qVar ω)) : φ = ψ := by
  refine hom_ext (by ext r; exact hinl r) (FreeAlgebra.hom_ext <| funext fun ω ↦ ?_)
  simpa only [Function.comp_apply, AlgHom.comp_apply, ← qVar_def] using hq ω

/-- Coproduct universal property of `FreeProductOpAlg k R Ω` as an equivalence. -/
def liftEquiv : ((R →ₐ[k] B) × (FreeAlgebra k Ω →ₐ[k] B)) ≃ (FreeProductOpAlg k R Ω →ₐ[k] B) where
  toFun p := lift p.1 p.2
  invFun φ := (φ.comp inl, φ.comp inr)
  left_inv p := Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2)
  right_inv _ := hom_ext (lift_comp_inl _ _) (lift_comp_inr _ _)

@[simp, grind =]
lemma liftEquiv_apply (p : (R →ₐ[k] B) × (FreeAlgebra k Ω →ₐ[k] B)) : liftEquiv p = lift p.1 p.2 :=
  rfl

@[simp, grind =]
lemma liftEquiv_symm_apply (φ : FreeProductOpAlg k R Ω →ₐ[k] B) :
    liftEquiv.symm φ = (φ.comp inl, φ.comp inr) := rfl

end Universal

/-- Subalgebra induction principle on `FreeProductOpAlg k R Ω`. -/
theorem induction_on {motive : FreeProductOpAlg k R Ω → Prop}
    (inl : ∀ r : R, motive (FreeProductOpAlg.inl r))
    (qVar : ∀ ω : Ω, motive (FreeProductOpAlg.qVar ω))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (a : FreeProductOpAlg k R Ω) : motive a := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (FreeProdRel k R Ω) a
  change motive (mkAlgHom x)
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, ← AlgHom.commutes FreeProductOpAlg.inl c]; exact inl (algebraMap k R c)
  | grade1 s =>
    rcases s with r | ω
    · rw [mkAlgHom_ι_inl]; exact inl r
    · rw [mkAlgHom_ι_inr]; exact qVar ω
  | mul _ _ hx hy => rw [map_mul]; exact mul _ _ hx hy
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

end FreeProductOpAlg

end FreeProductOpAlg

/-! ### Ring of multiple Rota–Baxter operators $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ -/

section MRBOperatorRing

/-- Defining relation on `FreeProductOpAlg k R Ω` generating the ideal $I_{R, Q_\Omega}$:
$Q_\alpha r Q_\beta - P_\alpha(r) Q_\beta + Q_\beta P_\alpha(r)
+ \mathrm{wt}_\beta Q_\alpha r + \mathrm{wt}_\alpha Q_\beta r \sim 0$. -/
inductive MRBOperatorRel {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    FreeProductOpAlg k R Ω → FreeProductOpAlg k R Ω → Prop
  /-- Generator of the multiple Rota–Baxter operator relation. -/
  | rel (α β : Ω) (r : R) : MRBOperatorRel wt P
      (FreeProductOpAlg.qVar α * FreeProductOpAlg.inl r * FreeProductOpAlg.qVar β -
        FreeProductOpAlg.inl (P α r) * FreeProductOpAlg.qVar β +
        FreeProductOpAlg.qVar β * FreeProductOpAlg.inl (P α r) +
        wt β • (FreeProductOpAlg.qVar α * FreeProductOpAlg.inl r) +
        wt α • (FreeProductOpAlg.qVar β * FreeProductOpAlg.inl r)) 0

/-- The ring of multiple Rota–Baxter operators $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ associated
to $(R, P_\Omega)$ of pair weight $(\mathrm{wt}, \mathrm{wt})$. -/
def MRBOperatorRing {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) : Type _ :=
  RingQuot (MRBOperatorRel wt P)

namespace MRBOperatorRing

variable {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Ring structure on `MRBOperatorRing wt P`. -/
instance instRing (wt : Ω → k) (P : Ω → R →ₗ[k] R) : Ring (MRBOperatorRing wt P) :=
  inferInstanceAs (Ring (RingQuot (MRBOperatorRel wt P)))

/-- Unital $k$-algebra structure on `MRBOperatorRing wt P`. -/
instance instAlgebra (wt : Ω → k) (P : Ω → R →ₗ[k] R) : Algebra k (MRBOperatorRing wt P) :=
  inferInstanceAs (Algebra k (RingQuot (MRBOperatorRel wt P)))

/-- Default zero element of `MRBOperatorRing wt P`. -/
instance instInhabited (wt : Ω → k) (P : Ω → R →ₗ[k] R) : Inhabited (MRBOperatorRing wt P) := ⟨0⟩

section BasicAPI

variable {wt : Ω → k} {P : Ω → R →ₗ[k] R}

/-- Canonical quotient $k$-algebra projection onto `MRBOperatorRing wt P`. -/
def ofFreeProduct : FreeProductOpAlg k R Ω →ₐ[k] MRBOperatorRing wt P :=
  RingQuot.mkAlgHom k (MRBOperatorRel wt P)

/-- Canonical $k$-algebra morphism $R \to R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
def ofRing : R →ₐ[k] MRBOperatorRing wt P := ofFreeProduct.comp FreeProductOpAlg.inl

lemma ofRing_def : ofRing (wt := wt) (P := P) = ofFreeProduct.comp FreeProductOpAlg.inl := rfl

/-- The $\omega$-th formal operator generator $Q_\omega$ in
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
def qVar (ω : Ω) : MRBOperatorRing wt P := ofFreeProduct (FreeProductOpAlg.qVar ω)

lemma qVar_def (ω : Ω) : qVar (wt := wt) (P := P) ω = ofFreeProduct (FreeProductOpAlg.qVar ω) := rfl

@[simp, grind =]
lemma ofFreeProduct_inl (r : R) :
    ofFreeProduct (FreeProductOpAlg.inl r) = ofRing (wt := wt) (P := P) r := rfl

@[simp, grind =]
lemma ofFreeProduct_qVar (ω : Ω) :
    ofFreeProduct (FreeProductOpAlg.qVar ω) = qVar (wt := wt) (P := P) ω := rfl

/-- Defining identity in $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$:
$Q_\alpha r Q_\beta - P_\alpha(r) Q_\beta + Q_\beta P_\alpha(r)
+ \mathrm{wt}_\beta Q_\alpha r + \mathrm{wt}_\alpha Q_\beta r = 0$. -/
theorem rel_eq_zero (α β : Ω) (r : R) :
    qVar (wt := wt) (P := P) α * ofRing r * qVar β - ofRing (P α r) * qVar β +
      qVar β * ofRing (P α r) + wt β • (qVar α * ofRing r) + wt α • (qVar β * ofRing r) = 0 := by
  have h : ofFreeProduct (wt := wt) (P := P) _ = ofFreeProduct 0 :=
    RingQuot.mkAlgHom_rel k (MRBOperatorRel.rel (wt := wt) (P := P) α β r)
  simpa only [map_add, map_sub, map_mul, map_smul, map_zero, ofFreeProduct_inl,
    ofFreeProduct_qVar] using h

/-- Rewriting form of the operator relation in $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$:
$P_\alpha(r) Q_\beta = Q_\alpha r Q_\beta + Q_\beta P_\alpha(r)
+ \mathrm{wt}_\beta Q_\alpha r + \mathrm{wt}_\alpha Q_\beta r$. -/
theorem ofRing_apply_mul_qVar (α β : Ω) (r : R) :
    ofRing (wt := wt) (P := P) (P α r) * qVar β =
      qVar α * ofRing r * qVar β + qVar β * ofRing (P α r) +
        wt β • (qVar α * ofRing r) + wt α • (qVar β * ofRing r) :=
  eq_of_sub_eq_zero (by rw [← neg_zero, ← rel_eq_zero (wt := wt) (P := P) α β r]; abel)

section LiftAlgHom

variable {B : Type*} [Ring B] [Algebra k B] (f : R →ₐ[k] B) (q : Ω → B)
  (hrel : ∀ α β : Ω, ∀ r : R, f (P α r) * q β =
    q α * f r * q β + q β * f (P α r) + wt β • (q α * f r) + wt α • (q β * f r))

/-- Universal $k$-algebra homomorphism out of `MRBOperatorRing wt P` induced by $f : R \to B$ and
$q : \Omega \to B$ satisfying the multiple Rota–Baxter operator relation. -/
def liftAlgHom : MRBOperatorRing wt P →ₐ[k] B :=
  RingQuot.liftAlgHom k
    ⟨FreeProductOpAlg.lift f (FreeAlgebra.lift k q), by
      rintro _ _ ⟨α, β, r⟩
      simp only [map_add, map_sub, map_mul, map_smul, map_zero, FreeProductOpAlg.lift_inl,
        FreeProductOpAlg.lift_qVar, FreeAlgebra.lift_ι_apply, hrel α β r]
      abel⟩

@[simp, grind =]
lemma liftAlgHom_ofRing (r : R) : liftAlgHom (wt := wt) (P := P) f q hrel (ofRing r) = f r := by
  change RingQuot.liftAlgHom k _
      (RingQuot.mkAlgHom k (MRBOperatorRel wt P) (FreeProductOpAlg.inl r)) = f r
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeProductOpAlg.lift_inl]

@[simp, grind =]
lemma liftAlgHom_comp_ofRing : (liftAlgHom (wt := wt) (P := P) f q hrel).comp ofRing = f := by
  ext r; exact liftAlgHom_ofRing f q hrel r

@[simp, grind =]
lemma liftAlgHom_qVar (ω : Ω) : liftAlgHom (wt := wt) (P := P) f q hrel (qVar ω) = q ω := by
  change RingQuot.liftAlgHom k _
      (RingQuot.mkAlgHom k (MRBOperatorRel wt P) (FreeProductOpAlg.qVar ω)) = q ω
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeProductOpAlg.lift_qVar, FreeAlgebra.lift_ι_apply]

end LiftAlgHom

/-- Two $k$-algebra homomorphisms out of `MRBOperatorRing wt P` are equal iff they agree on
`ofRing r` and `qVar ω` (also generates `algHom_ext_iff`). -/
@[ext]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra k B] {φ ψ : MRBOperatorRing wt P →ₐ[k] B}
    (hR : ∀ r : R, φ (ofRing r) = ψ (ofRing r))
    (hQ : ∀ ω : Ω, φ (qVar ω) = ψ (qVar ω)) : φ = ψ :=
  RingQuot.ringQuot_ext' k φ ψ (FreeProductOpAlg.hom_ext_qVar hR hQ)

/-- Structural induction principle for `MRBOperatorRing wt P`. -/
theorem induction_on {motive : MRBOperatorRing wt P → Prop}
    (ofRing : ∀ r : R, motive (MRBOperatorRing.ofRing r))
    (qVar : ∀ ω : Ω, motive (MRBOperatorRing.qVar ω))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (a : MRBOperatorRing wt P) : motive a := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (MRBOperatorRel wt P) a
  change motive (ofFreeProduct x)
  induction x using FreeProductOpAlg.induction_on with
  | inl r => exact ofRing r
  | qVar ω => exact qVar ω
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | mul _ _ hx hy => rw [map_mul]; exact mul _ _ hx hy

/-- Augmentation $k$-algebra retraction $R_{\mathrm{MRB}}\langle Q_\Omega\rangle \to R$ sending
`ofRing r ↦ r` and `qVar ω ↦ 0`. -/
def augmentation : MRBOperatorRing wt P →ₐ[k] R :=
  liftAlgHom (AlgHom.id k R) 0 fun _ _ _ ↦ by simp

@[simp, grind =]
lemma augmentation_ofRing (r : R) : augmentation (ofRing (wt := wt) (P := P) r) = r :=
  liftAlgHom_ofRing (AlgHom.id k R) 0 _ r

@[simp, grind =]
lemma augmentation_qVar (ω : Ω) : augmentation (qVar (wt := wt) (P := P) ω) = 0 :=
  liftAlgHom_qVar (AlgHom.id k R) 0 _ ω

/-- The canonical $k$-algebra map $R \to R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ is injective. -/
theorem ofRing_injective : Function.Injective (ofRing (wt := wt) (P := P)) :=
  (Function.LeftInverse.injective (g := augmentation) augmentation_ofRing)

@[simp, grind =]
lemma ofRing_inj {r₁ r₂ : R} : ofRing (wt := wt) (P := P) r₁ = ofRing r₂ ↔ r₁ = r₂ :=
  ofRing_injective.eq_iff

@[simp, grind =]
lemma ofRing_eq_zero_iff {r : R} : ofRing (wt := wt) (P := P) r = 0 ↔ r = 0 :=
  map_eq_zero_iff ofRing ofRing_injective

/-- `MRBOperatorRing wt P` is nontrivial whenever $R$ is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (MRBOperatorRing wt P) :=
  ⟨ofRing 0, ofRing 1, fun h ↦ zero_ne_one (ofRing_injective h)⟩

end BasicAPI

/-- Universal property of `MRBOperatorRing wt P` bundled as an equivalence. -/
def liftEquiv {B : Type*} [Ring B] [Algebra k B] (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    { p : (R →ₐ[k] B) × (Ω → B) // ∀ α β : Ω, ∀ r : R,
        p.1 (P α r) * p.2 β = p.2 α * p.1 r * p.2 β + p.2 β * p.1 (P α r) +
          wt β • (p.2 α * p.1 r) + wt α • (p.2 β * p.1 r) } ≃
      (MRBOperatorRing wt P →ₐ[k] B) where
  toFun p := liftAlgHom p.1.1 p.1.2 p.2
  invFun φ := ⟨(φ.comp ofRing, fun ω ↦ φ (qVar ω)), fun α β r ↦ by
    simp only [AlgHom.comp_apply, ← map_mul, ← map_smul, ← map_add]
    exact congr_arg φ (ofRing_apply_mul_qVar α β r)⟩
  left_inv _ := Subtype.ext (Prod.ext (liftAlgHom_comp_ofRing _ _ _)
    (funext (liftAlgHom_qVar _ _ _)))
  right_inv _ := algHom_ext (fun _ ↦ liftAlgHom_ofRing _ _ _ _) (fun _ ↦ liftAlgHom_qVar _ _ _ _)

@[simp, grind =]
lemma liftEquiv_apply {B : Type*} [Ring B] [Algebra k B] (wt : Ω → k) (P : Ω → R →ₗ[k] R)
    (p : { p : (R →ₐ[k] B) × (Ω → B) // ∀ α β : Ω, ∀ r : R,
      p.1 (P α r) * p.2 β = p.2 α * p.1 r * p.2 β + p.2 β * p.1 (P α r) +
        wt β • (p.2 α * p.1 r) + wt α • (p.2 β * p.1 r) }) :
    liftEquiv wt P p = liftAlgHom p.1.1 p.1.2 p.2 := rfl

/-! ### Canonical self left $(R, P_\Omega)$-module structure and left ideal correspondence -/

/-- Canonical left $R$-module structure on `MRBOperatorRing wt P` defined by
$r \cdot a = \mathrm{ofRing}(r) \, a$. -/
instance (priority := 900) instModuleRing (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    Module R (MRBOperatorRing wt P) where
  smul r a := ofRing r * a
  one_smul a := by change ofRing 1 * a = a; rw [map_one, one_mul]
  mul_smul r₁ r₂ a := by
    change ofRing (r₁ * r₂) * a = ofRing r₁ * (ofRing r₂ * a); rw [map_mul, mul_assoc]
  smul_zero r := mul_zero (ofRing r)
  smul_add r a b := mul_add (ofRing r) a b
  add_smul r₁ r₂ a := by
    change ofRing (r₁ + r₂) * a = ofRing r₁ * a + ofRing r₂ * a; rw [map_add, add_mul]
  zero_smul a := by change ofRing 0 * a = 0; rw [map_zero, zero_mul]

lemma ring_smul_def {wt : Ω → k} {P : Ω → R →ₗ[k] R} (r : R) (a : MRBOperatorRing wt P) :
    r • a = ofRing r * a := rfl

/-- Compatibility of the $k$-algebra scalar action and left $R$-action on `MRBOperatorRing wt P`. -/
instance instIsScalarTower (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsScalarTower k R (MRBOperatorRing wt P) where
  smul_assoc c r a := by
    change ofRing (c • r) * a = c • (ofRing r * a); rw [map_smul, smul_mul_assoc]

/-- Associativity $(r \cdot a) b = r \cdot (a b)$ on `MRBOperatorRing wt P`. -/
instance instIsScalarTowerSelf (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsScalarTower R (MRBOperatorRing wt P) (MRBOperatorRing wt P) where
  smul_assoc r a b := mul_assoc (ofRing r) a b

/-- Commutativity between the left $R$-action and right multiplication on `MRBOperatorRing wt P`. -/
instance instSMulCommClassOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    SMulCommClass R (MRBOperatorRing wt P)ᵐᵒᵖ (MRBOperatorRing wt P) where
  smul_comm r b a := (mul_assoc (ofRing r) a b.unop).symm

/-- Canonical $\Omega$-indexed family of $k$-linear operators $\overline{P}_\omega(a) = Q_\omega a$
on `MRBOperatorRing wt P` defined by left multiplication by `qVar ω`. -/
def barOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) (ω : Ω) :
    MRBOperatorRing wt P →ₗ[k] MRBOperatorRing wt P := LinearMap.mulLeft k (qVar ω)

lemma barOp_def (wt : Ω → k) (P : Ω → R →ₗ[k] R) (ω : Ω) :
    barOp wt P ω = LinearMap.mulLeft k (qVar ω) := rfl

@[simp, grind =]
lemma barOp_apply (wt : Ω → k) (P : Ω → R →ₗ[k] R) (ω : Ω) (a : MRBOperatorRing wt P) :
    barOp wt P ω a = qVar ω * a := rfl

/-- Equipped with `barOp wt P`, $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ is a left
$(R, P_\Omega)$-module. -/
theorem isLeftMRBModule_barOp (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsLeftMRBModule wt P (barOp wt P) := by
  rw [isLeftMRBModule_iff]; intro α β x a; simp only [barOp_apply, ring_smul_def]
  have h := congr_arg (· * a) (ofRing_apply_mul_qVar (wt := wt) (P := P) α β x)
  simpa only [add_mul, smul_mul_assoc, mul_assoc] using h

/-- Restricting scalars of any left ideal $I$ of `MRBOperatorRing wt P` to $R$ yields an
operator-invariant left $R$-submodule with respect to `barOp wt P`. -/
theorem isLeftMRBSubmodule_restrictScalars {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (I : Ideal (MRBOperatorRing wt P)) : IsLeftMRBSubmodule (barOp wt P) (I.restrictScalars R) := by
  rw [isLeftMRBSubmodule_iff]; intro ω x hx
  rw [Submodule.restrictScalars_mem] at hx ⊢; rw [barOp_apply]; exact I.smul_mem (qVar ω) hx

/-- Every left ideal $I$ of `MRBOperatorRing wt P` is a left $(R, P_\Omega)$-module under
`restrictSubmoduleOp`. -/
theorem isLeftMRBModule_leftIdeal {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (I : Ideal (MRBOperatorRing wt P)) :
    IsLeftMRBModule wt P (restrictSubmoduleOp (barOp wt P) (I.restrictScalars R)
      (isLeftMRBSubmodule_restrictScalars I)) :=
  (isLeftMRBModule_barOp wt P).restrictSubmodule (isLeftMRBSubmodule_restrictScalars I)

/-- Any `barOp wt P`-invariant left $R$-submodule of `MRBOperatorRing wt P` is closed under left
multiplication by arbitrary elements of `MRBOperatorRing wt P`. -/
theorem mul_mem_of_isLeftMRBSubmodule {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {J : Submodule R (MRBOperatorRing wt P)} (hJ : IsLeftMRBSubmodule (barOp wt P) J)
    (a : MRBOperatorRing wt P) {x : MRBOperatorRing wt P} (hx : x ∈ J) : a * x ∈ J := by
  have hgen : ∀ ⦃y : MRBOperatorRing wt P⦄, y ∈ J → a * y ∈ J := by
    induction a using induction_on with
    | ofRing r => intro y hy; rw [← ring_smul_def]; exact J.smul_mem r hy
    | qVar ω => intro y hy; rw [← barOp_apply]; exact (isLeftMRBSubmodule_iff _ _).mp hJ ω y hy
    | add _ _ ha hb => intro y hy; rw [add_mul]; exact J.add_mem (ha hy) (hb hy)
    | mul _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha (hb hy)
  exact hgen hx

/-- Promote a `barOp wt P`-invariant left $R$-submodule to a left ideal of
`MRBOperatorRing wt P`. -/
def idealOfLeftMRBSubmodule {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (J : Submodule R (MRBOperatorRing wt P)) (hJ : IsLeftMRBSubmodule (barOp wt P) J) :
    Ideal (MRBOperatorRing wt P) where
  carrier := J
  add_mem' hx hy := J.add_mem hx hy
  zero_mem' := J.zero_mem
  smul_mem' a _ hx := mul_mem_of_isLeftMRBSubmodule hJ a hx

@[simp, grind =]
lemma mem_idealOfLeftMRBSubmodule {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (J : Submodule R (MRBOperatorRing wt P)) (hJ : IsLeftMRBSubmodule (barOp wt P) J)
    (x : MRBOperatorRing wt P) : x ∈ idealOfLeftMRBSubmodule J hJ ↔ x ∈ J := Iff.rfl

@[simp, grind =]
lemma restrictScalars_idealOfLeftMRBSubmodule {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (J : Submodule R (MRBOperatorRing wt P)) (hJ : IsLeftMRBSubmodule (barOp wt P) J) :
    (idealOfLeftMRBSubmodule J hJ).restrictScalars R = J := SetLike.coe_injective rfl

@[simp, grind =]
lemma idealOfLeftMRBSubmodule_restrictScalars {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (I : Ideal (MRBOperatorRing wt P)) :
    idealOfLeftMRBSubmodule (I.restrictScalars R) (isLeftMRBSubmodule_restrictScalars I) = I :=
  SetLike.coe_injective rfl

/-- Order isomorphism between left ideals of $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ and
`barOp wt P`-invariant left $R$-submodules of $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
def leftIdealOrderIsoLeftMRBSubmodule (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    Ideal (MRBOperatorRing wt P) ≃o
      { J : Submodule R (MRBOperatorRing wt P) // IsLeftMRBSubmodule (barOp wt P) J } where
  toFun I := ⟨I.restrictScalars R, isLeftMRBSubmodule_restrictScalars I⟩
  invFun J := idealOfLeftMRBSubmodule J.1 J.2
  left_inv := idealOfLeftMRBSubmodule_restrictScalars
  right_inv J := Subtype.ext (restrictScalars_idealOfLeftMRBSubmodule J.1 J.2)
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma coe_leftIdealOrderIsoLeftMRBSubmodule_apply {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (I : Ideal (MRBOperatorRing wt P)) :
    (leftIdealOrderIsoLeftMRBSubmodule wt P I).1 = I.restrictScalars R := rfl

@[simp, grind =]
lemma leftIdealOrderIsoLeftMRBSubmodule_symm_apply {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (J : { J : Submodule R (MRBOperatorRing wt P) // IsLeftMRBSubmodule (barOp wt P) J }) :
    (leftIdealOrderIsoLeftMRBSubmodule wt P).symm J = idealOfLeftMRBSubmodule J.1 J.2 := rfl

end MRBOperatorRing

end MRBOperatorRing

/-! ### Left $(R, P_\Omega)$-module and left $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module
equivalences -/

section LeftToOperator

variable {k R Ω S : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S}

/-- Representation $R_{\mathrm{MRB}}\langle Q_\Omega\rangle \to \mathrm{End}_k(S)$ induced by a left
$(R, P_\Omega)$-module structure $(S, s_{\mathrm{op}})$. -/
def IsLeftMRBModule.toOperatorEndAlgHom (hS : IsLeftMRBModule wt P sOp) :
    MRBOperatorRing wt P →ₐ[k] Module.End k S :=
  MRBOperatorRing.liftAlgHom (Algebra.lsmul k k S) sOp fun α β r ↦ by
    ext s; exact IsLeftMRBModule.smul_op hS α β r s

@[simp, grind =]
lemma IsLeftMRBModule.toOperatorEndAlgHom_ofRing (hS : IsLeftMRBModule wt P sOp) (r : R) :
    IsLeftMRBModule.toOperatorEndAlgHom hS (MRBOperatorRing.ofRing r) = Algebra.lsmul k k S r :=
  MRBOperatorRing.liftAlgHom_ofRing _ _ _ r

/-- Action of `toOperatorEndAlgHom` on `ofRing r` applied to an element of $S$. -/
@[grind =]
lemma IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply
    (hS : IsLeftMRBModule wt P sOp) (r : R) (s : S) :
    IsLeftMRBModule.toOperatorEndAlgHom hS (MRBOperatorRing.ofRing r) s = r • s := by
  rw [IsLeftMRBModule.toOperatorEndAlgHom_ofRing, Algebra.lsmul_coe]

@[simp, grind =]
lemma IsLeftMRBModule.toOperatorEndAlgHom_qVar (hS : IsLeftMRBModule wt P sOp) (ω : Ω) :
    IsLeftMRBModule.toOperatorEndAlgHom hS (MRBOperatorRing.qVar ω) = sOp ω :=
  MRBOperatorRing.liftAlgHom_qVar _ _ _ ω

/-- Action of `toOperatorEndAlgHom` on `qVar ω` applied to an element of $S$. -/
@[grind =]
lemma IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply
    (hS : IsLeftMRBModule wt P sOp) (ω : Ω) (s : S) :
    IsLeftMRBModule.toOperatorEndAlgHom hS (MRBOperatorRing.qVar ω) s = sOp ω s := by
  rw [IsLeftMRBModule.toOperatorEndAlgHom_qVar]

/-- Left `MRBOperatorRing wt P`-module structure on $S$ induced by a left $(R, P_\Omega)$-module. -/
@[instance_reducible]
def IsLeftMRBModule.toOperatorRingModule (hS : IsLeftMRBModule wt P sOp) :
    Module (MRBOperatorRing wt P) S :=
  Module.compHom S (IsLeftMRBModule.toOperatorEndAlgHom hS).toRingHom

@[simp]
lemma IsLeftMRBModule.toOperatorRingModule_ofRing_smul
    (hS : IsLeftMRBModule wt P sOp) (r : R) (s : S) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     MRBOperatorRing.ofRing (wt := wt) (P := P) r • s) = r • s :=
  IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply hS r s

@[simp]
lemma IsLeftMRBModule.toOperatorRingModule_qVar_smul
    (hS : IsLeftMRBModule wt P sOp) (ω : Ω) (s : S) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     MRBOperatorRing.qVar (wt := wt) (P := P) ω • s) = sOp ω s :=
  IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply hS ω s

/-- Scalar-tower compatibility between `Module k S` and `hS.toOperatorRingModule`. -/
theorem IsLeftMRBModule.toOperatorRingModule_isScalarTower (hS : IsLeftMRBModule wt P sOp) :
    let _ := IsLeftMRBModule.toOperatorRingModule hS
    IsScalarTower k (MRBOperatorRing wt P) S := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  refine IsScalarTower.of_algebraMap_smul fun c s ↦ ?_
  change IsLeftMRBModule.toOperatorEndAlgHom hS (algebraMap k (MRBOperatorRing wt P) c) s = c • s
  rw [AlgHom.commutes]; rfl

/-- Scalar-tower compatibility between `Module R S` and `hS.toOperatorRingModule`. -/
theorem IsLeftMRBModule.toOperatorRingModule_isScalarTower_ring (hS : IsLeftMRBModule wt P sOp) :
    let _ := IsLeftMRBModule.toOperatorRingModule hS
    IsScalarTower R (MRBOperatorRing wt P) S := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  refine ⟨fun r a s ↦ ?_⟩
  change IsLeftMRBModule.toOperatorEndAlgHom hS (MRBOperatorRing.ofRing r * a) s =
    r • IsLeftMRBModule.toOperatorEndAlgHom hS a s
  rw [map_mul, mul_apply_eq_comp, IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply]

end LeftToOperator

/-- On `(MRBOperatorRing wt P, barOp wt P)`, the induced `MRBOperatorRing wt P`-module structure
coincides with regular left multiplication. -/
theorem MRBOperatorRing.toOperatorRingModule_barOp
    {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R] (wt : Ω → k) (P : Ω → R →ₗ[k] R) :
    IsLeftMRBModule.toOperatorRingModule (MRBOperatorRing.isLeftMRBModule_barOp wt P) =
      (inferInstance : Module (MRBOperatorRing wt P) (MRBOperatorRing wt P)) := by
  have hEnd : IsLeftMRBModule.toOperatorEndAlgHom (MRBOperatorRing.isLeftMRBModule_barOp wt P) =
      Algebra.lsmul k k (MRBOperatorRing wt P) :=
    MRBOperatorRing.algHom_ext
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp [MRBOperatorRing.ring_smul_def])
      (fun _ ↦ LinearMap.ext fun _ ↦ by simp)
  refine Module.ext' _ _ fun a b ↦ ?_
  change IsLeftMRBModule.toOperatorEndAlgHom (MRBOperatorRing.isLeftMRBModule_barOp wt P) a b =
    a * b
  rw [hEnd, Algebra.lsmul_apply, smul_eq_mul]

/-! ### Universal rank-$1$ free property of `(MRBOperatorRing wt P, barOp wt P)` -/

namespace MRBOperatorRing

section FreeRankOne

variable {k R Ω M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}

/-- Canonical `LeftMRBHom` out of `(MRBOperatorRing wt P, barOp wt P)` sending $1 \mapsto m_0$. -/
def freeLift (hM : IsLeftMRBModule wt P mOp) (m₀ : M) : LeftMRBHom R (barOp wt P) mOp where
  toFun a := IsLeftMRBModule.toOperatorEndAlgHom hM a m₀
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]
  map_smul' _ _ := by
    simp only [ring_smul_def, map_mul, mul_apply_eq_comp,
      IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply, RingHom.id_apply]
  map_op' _ _ := by
    simp only [barOp_apply, map_mul, mul_apply_eq_comp,
      IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply]

@[simp, grind =]
lemma freeLift_apply (hM : IsLeftMRBModule wt P mOp) (m₀ : M) (a : MRBOperatorRing wt P) :
    freeLift hM m₀ a = IsLeftMRBModule.toOperatorEndAlgHom hM a m₀ := rfl

/-- Evaluating `freeLift hM m₀` at $1$ recovers $m_0$. -/
@[grind =]
lemma freeLift_one (hM : IsLeftMRBModule wt P mOp) (m₀ : M) : freeLift hM m₀ 1 = m₀ := by
  simp only [freeLift_apply, map_one, one_apply_eq_self]

/-- Every `LeftMRBHom` out of `(MRBOperatorRing wt P, barOp wt P)` acts via `toOperatorEndAlgHom` on
its value at $1$. -/
theorem apply_eq_toOperatorEndAlgHom_apply_one (hM : IsLeftMRBModule wt P mOp)
    (φ : LeftMRBHom R (barOp wt P) mOp) (a : MRBOperatorRing wt P) :
    φ a = IsLeftMRBModule.toOperatorEndAlgHom hM a (φ 1) := by
  have hmul : ∀ x : MRBOperatorRing wt P,
      φ (a * x) = IsLeftMRBModule.toOperatorEndAlgHom hM a (φ x) := by
    induction a using induction_on with
    | ofRing r =>
      intro x; rw [← ring_smul_def, map_smul, IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply]
    | qVar ω =>
      intro x; rw [← barOp_apply, φ.map_op, IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply]
    | add _ _ ha hb => intro x; rw [add_mul, map_add, ha, hb, map_add, LinearMap.add_apply]
    | mul _ _ ha hb => intro x; rw [mul_assoc, ha, hb, map_mul, mul_apply_eq_comp]
  simpa only [mul_one] using hmul 1

/-- Universal rank-$1$ free property of `(MRBOperatorRing wt P, barOp wt P)`. -/
theorem existsUnique_leftMRBHom_eval_one (hM : IsLeftMRBModule wt P mOp) (m₀ : M) :
    ∃! φ : LeftMRBHom R (barOp wt P) mOp, φ 1 = m₀ :=
  ⟨freeLift hM m₀, freeLift_one hM m₀, fun φ hφ ↦ LeftMRBHom.ext fun a ↦ by
    rw [apply_eq_toOperatorEndAlgHom_apply_one hM φ a, hφ, freeLift_apply]⟩

/-- Evaluation at $1 \in R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ yields a $k$-linear isomorphism
$\mathrm{Hom}_{(R, P_\Omega)}(R_{\mathrm{MRB}}\langle Q_\Omega\rangle, M) \simeq_k M$. -/
def evalOneEquiv (hM : IsLeftMRBModule wt P mOp) : LeftMRBHom R (barOp wt P) mOp ≃ₗ[k] M where
  toFun φ := φ 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := freeLift hM
  left_inv φ := LeftMRBHom.ext fun a ↦ (apply_eq_toOperatorEndAlgHom_apply_one hM φ a).symm
  right_inv := freeLift_one hM

@[simp, grind =]
lemma evalOneEquiv_apply (hM : IsLeftMRBModule wt P mOp) (φ : LeftMRBHom R (barOp wt P) mOp) :
    evalOneEquiv hM φ = φ 1 := rfl

@[simp, grind =]
lemma evalOneEquiv_symm_apply (hM : IsLeftMRBModule wt P mOp) (m₀ : M) :
    (evalOneEquiv hM).symm m₀ = freeLift hM m₀ := rfl

end FreeRankOne

/-! ### Converse left module construction, round-trips, and morphism equivalence -/

section LeftFromOperator

variable {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Restriction of scalars of a left `MRBOperatorRing wt P`-module $S$ to $R$ along `ofRing`. -/
@[instance_reducible]
def toRingModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (S : Type*)
    [AddCommGroup S] [Module (MRBOperatorRing wt P) S] : Module R S :=
  Module.compHom S (ofRing (wt := wt) (P := P)).toRingHom

/-- Restriction of scalars of a left `MRBOperatorRing wt P`-module $S$ to $k$ along `algebraMap`. -/
@[instance_reducible]
def toBaseModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (S : Type*)
    [AddCommGroup S] [Module (MRBOperatorRing wt P) S] : Module k S :=
  Module.compHom S (algebraMap k (MRBOperatorRing wt P))

/-- Scalar-tower compatibility for `toBaseModule` over `MRBOperatorRing wt P`. -/
theorem isScalarTower_toBaseModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (S : Type*)
    [AddCommGroup S] [Module (MRBOperatorRing wt P) S] :
    let _ := toBaseModule wt P S
    IsScalarTower k (MRBOperatorRing wt P) S := by
  let _ := toBaseModule wt P S
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Scalar-tower compatibility between a compatible $k$-action and `toRingModule`. -/
theorem isScalarTower_toRingModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (S : Type*)
    [AddCommGroup S] [Module k S] [Module (MRBOperatorRing wt P) S]
    [IsScalarTower k (MRBOperatorRing wt P) S] :
    let _ := toRingModule wt P S
    IsScalarTower k R S := by
  let _ := toRingModule wt P S
  refine ⟨fun c r s ↦ ?_⟩
  change ofRing (wt := wt) (P := P) (c • r) • s = c • (ofRing (wt := wt) (P := P) r • s)
  rw [map_smul, smul_assoc]

end LeftFromOperator

end MRBOperatorRing

section LeftModuleFromRing

variable {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]
  (wt : Ω → k) (P : Ω → R →ₗ[k] R)
  {S : Type*} [AddCommGroup S] [Module k S] [instAS : Module (MRBOperatorRing wt P) S]
  [IsScalarTower k (MRBOperatorRing wt P) S]

/-- Operator family $\mathfrak{s}_\omega(s) = Q_\omega \cdot s$ on any left
`MRBOperatorRing wt P`-module $S$. -/
def operatorFromRing (ω : Ω) : S →ₗ[k] S :=
  Algebra.lsmul k k S (MRBOperatorRing.qVar (wt := wt) (P := P) ω)

lemma operatorFromRing_def (ω : Ω) :
    operatorFromRing wt P (S := S) ω =
      Algebra.lsmul k k S (MRBOperatorRing.qVar (wt := wt) (P := P) ω) := rfl

@[simp, grind =]
lemma operatorFromRing_apply (ω : Ω) (s : S) :
    operatorFromRing wt P ω s = MRBOperatorRing.qVar (wt := wt) (P := P) ω • s := rfl

/-- Every left $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module $S$ becomes a left
$(R, P_\Omega)$-module under `MRBOperatorRing.toRingModule` and `operatorFromRing wt P`. -/
theorem isLeftMRBModule_operatorFromRing :
    let _ := MRBOperatorRing.toRingModule wt P S
    IsLeftMRBModule wt P (operatorFromRing wt P (S := S)) := by
  let _ := MRBOperatorRing.toRingModule wt P S
  have hsmul : ∀ (r : R) (u : S),
      r • u = MRBOperatorRing.ofRing (wt := wt) (P := P) r • u := fun _ _ ↦ rfl
  rw [isLeftMRBModule_iff]; intro α β x s; simp only [operatorFromRing_apply, hsmul]
  have h := congr_arg (· • s) (MRBOperatorRing.ofRing_apply_mul_qVar (wt := wt) (P := P) α β x)
  simpa only [add_smul, mul_smul, smul_assoc] using h

/-- Round-trip identity: the algebra representation induced by `isLeftMRBModule_operatorFromRing`
coincides with `Algebra.lsmul k k S`. -/
theorem toOperatorEndAlgHom_operatorFromRing :
    (let _ := MRBOperatorRing.toRingModule wt P S
     have _ := MRBOperatorRing.isScalarTower_toRingModule wt P S
     IsLeftMRBModule.toOperatorEndAlgHom (isLeftMRBModule_operatorFromRing wt P (S := S))) =
      Algebra.lsmul k k S := by
  let _ := MRBOperatorRing.toRingModule wt P S
  have _ := MRBOperatorRing.isScalarTower_toRingModule wt P S
  exact MRBOperatorRing.algHom_ext (fun _ ↦ LinearMap.ext fun _ ↦ by simp; rfl)
    (fun _ ↦ LinearMap.ext fun _ ↦ by simp)

/-- Round-trip identity: re-forming `toOperatorRingModule` from `isLeftMRBModule_operatorFromRing`
recovers the original `Module (MRBOperatorRing wt P) S` structure. -/
theorem toOperatorRingModule_operatorFromRing :
    (let _ := MRBOperatorRing.toRingModule wt P S
     have _ := MRBOperatorRing.isScalarTower_toRingModule wt P S
     IsLeftMRBModule.toOperatorRingModule (isLeftMRBModule_operatorFromRing wt P (S := S))) =
      instAS := by
  let _ := MRBOperatorRing.toRingModule wt P S
  have _ := MRBOperatorRing.isScalarTower_toRingModule wt P S
  refine Module.ext' _ _ fun a s ↦ ?_
  change IsLeftMRBModule.toOperatorEndAlgHom
    (isLeftMRBModule_operatorFromRing wt P (S := S)) a s = a • s
  rw [toOperatorEndAlgHom_operatorFromRing, Algebra.lsmul_coe]

end LeftModuleFromRing

section LeftRoundTrip

variable {k R Ω S : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup S] [instkS : Module k S] [instRS : Module R S] [IsScalarTower k R S]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S}

/-- Round-trip identity: restricting `hS.toOperatorRingModule` back to $R$ recovers `Module R S`. -/
theorem toRingModule_toOperatorRingModule (hS : IsLeftMRBModule wt P sOp) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     MRBOperatorRing.toRingModule wt P S) = instRS :=
  Module.ext' _ _ fun r s ↦ IsLeftMRBModule.toOperatorRingModule_ofRing_smul hS r s

/-- Round-trip identity: restricting `hS.toOperatorRingModule` back to $k$ recovers `Module k S`. -/
theorem toBaseModule_toOperatorRingModule (hS : IsLeftMRBModule wt P sOp) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     MRBOperatorRing.toBaseModule wt P S) = instkS := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hS
  exact Module.ext' _ _ fun c s ↦ IsScalarTower.algebraMap_smul (MRBOperatorRing wt P) c s

/-- Round-trip identity: forming `operatorFromRing` on `hS.toOperatorRingModule` recovers `sOp`. -/
theorem operatorFromRing_toOperatorRingModule (hS : IsLeftMRBModule wt P sOp) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hS
     operatorFromRing wt P (S := S)) = sOp := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hS
  ext ω s; exact IsLeftMRBModule.toOperatorRingModule_qVar_smul hS ω s

end LeftRoundTrip

section LeftMorphisms

variable {k R Ω S T : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
  [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {sOp : Ω → S →ₗ[k] S} {tOp : Ω → T →ₗ[k] T}

/-- Promote a `LeftMRBHom` to an `MRBOperatorRing wt P`-linear map. -/
def IsLeftMRBModule.toOperatorLinearMap
    (hS : IsLeftMRBModule wt P sOp) (hT : IsLeftMRBModule wt P tOp)
    (f : LeftMRBHom R sOp tOp) :
    let _ := IsLeftMRBModule.toOperatorRingModule hS
    let _ := IsLeftMRBModule.toOperatorRingModule hT
    S →ₗ[MRBOperatorRing wt P] T := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  let _ := IsLeftMRBModule.toOperatorRingModule hT
  refine { toFun := f, map_add' := map_add f, map_smul' := fun a s ↦ ?_ }
  simp only [RingHom.id_apply]
  have hgen : ∀ x : S, f (IsLeftMRBModule.toOperatorEndAlgHom hS a x) =
      IsLeftMRBModule.toOperatorEndAlgHom hT a (f x) := by
    induction a using MRBOperatorRing.induction_on with
    | ofRing _ => intro x; simp only [IsLeftMRBModule.toOperatorEndAlgHom_ofRing_apply, map_smul]
    | qVar _ => intro x; simp only [IsLeftMRBModule.toOperatorEndAlgHom_qVar_apply, f.map_op]
    | add _ _ ha hb => intro x; simp only [map_add, LinearMap.add_apply, ha x, hb x]
    | mul _ _ ha hb => intro x; simp only [map_mul, mul_apply_eq_comp, ha _, hb x]
  exact hgen s

/-- Convert an `MRBOperatorRing wt P`-linear map back to a `LeftMRBHom`. -/
def IsLeftMRBModule.ofOperatorLinearMap
    (hS : IsLeftMRBModule wt P sOp) (hT : IsLeftMRBModule wt P tOp) :
    let _ := IsLeftMRBModule.toOperatorRingModule hS
    let _ := IsLeftMRBModule.toOperatorRingModule hT
    (S →ₗ[MRBOperatorRing wt P] T) → LeftMRBHom R sOp tOp := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  let _ := IsLeftMRBModule.toOperatorRingModule hT
  exact fun g ↦
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r s ↦ by
        simpa only [RingHom.id_apply, IsLeftMRBModule.toOperatorRingModule_ofRing_smul hS,
          IsLeftMRBModule.toOperatorRingModule_ofRing_smul hT] using
          g.map_smul (MRBOperatorRing.ofRing (wt := wt) (P := P) r) s
      map_op' := fun ω s ↦ by
        simpa only [IsLeftMRBModule.toOperatorRingModule_qVar_smul hS,
          IsLeftMRBModule.toOperatorRingModule_qVar_smul hT] using
          g.map_smul (MRBOperatorRing.qVar (wt := wt) (P := P) ω) s }

/-- A map $f : S \to T$ underlies a `LeftMRBHom` iff it underlies an `MRBOperatorRing wt P`-linear
map for the induced module structures. -/
theorem IsLeftMRBModule.exists_leftMRBHom_iff_exists_operatorLinearMap
    (hS : IsLeftMRBModule wt P sOp) (hT : IsLeftMRBModule wt P tOp) (f : S → T) :
    let _ := IsLeftMRBModule.toOperatorRingModule hS
    let _ := IsLeftMRBModule.toOperatorRingModule hT
    (∃ φ : LeftMRBHom R sOp tOp, ⇑φ = f) ↔ ∃ ψ : S →ₗ[MRBOperatorRing wt P] T, ⇑ψ = f := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  let _ := IsLeftMRBModule.toOperatorRingModule hT
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨IsLeftMRBModule.toOperatorLinearMap hS hT φ, hφ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨IsLeftMRBModule.ofOperatorLinearMap hS hT ψ, hψ⟩⟩

/-- $k$-linear isomorphism between `LeftMRBHom R sOp tOp` and `S →ₗ[MRBOperatorRing wt P] T`. -/
def leftMRBHomEquivOperatorLinearMap
    (hS : IsLeftMRBModule wt P sOp) (hT : IsLeftMRBModule wt P tOp) :
    let _ := IsLeftMRBModule.toOperatorRingModule hS
    let _ := IsLeftMRBModule.toOperatorRingModule hT
    have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hT
    LeftMRBHom R sOp tOp ≃ₗ[k] (S →ₗ[MRBOperatorRing wt P] T) := by
  let _ := IsLeftMRBModule.toOperatorRingModule hS
  let _ := IsLeftMRBModule.toOperatorRingModule hT
  have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hT
  exact
    { toFun := IsLeftMRBModule.toOperatorLinearMap hS hT
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      invFun := IsLeftMRBModule.ofOperatorLinearMap hS hT
      left_inv := fun _ ↦ LeftMRBHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

lemma leftMRBHomEquivOperatorLinearMap_apply
    (hS : IsLeftMRBModule wt P sOp) (hT : IsLeftMRBModule wt P tOp)
    (f : LeftMRBHom R sOp tOp) (s : S) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     let _ := IsLeftMRBModule.toOperatorRingModule hT
     have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hT
     leftMRBHomEquivOperatorLinearMap hS hT f s) = f s := rfl

lemma leftMRBHomEquivOperatorLinearMap_symm_apply
    (hS : IsLeftMRBModule wt P sOp) (hT : IsLeftMRBModule wt P tOp)
    (g : let _ := IsLeftMRBModule.toOperatorRingModule hS
      let _ := IsLeftMRBModule.toOperatorRingModule hT
      S →ₗ[MRBOperatorRing wt P] T) (s : S) :
    (let _ := IsLeftMRBModule.toOperatorRingModule hS
     let _ := IsLeftMRBModule.toOperatorRingModule hT
     have _ := IsLeftMRBModule.toOperatorRingModule_isScalarTower hT
     (leftMRBHomEquivOperatorLinearMap hS hT).symm g s) = g s := rfl

end LeftMorphisms

/-! ### Symmetric right $(R, P_\Omega)$-module and right
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module equivalences -/

section RightToOperator

variable {k R Ω M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}

variable (k R M) in
/-- Canonical $k$-algebra homomorphism $R \to \mathrm{End}_k(M)^{\mathrm{op}}$ induced by the right
$R$-module structure on $M$. -/
def rightSmulOpAlgHom : R →ₐ[k] (Module.End k M)ᵐᵒᵖ where
  toFun r := MulOpposite.op (Algebra.lsmul k k M (MulOpposite.op r))
  map_one' := by rw [MulOpposite.op_one, map_one, MulOpposite.op_one]
  map_mul' _ _ := by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
  map_add' _ _ := by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]
  commutes' c := by
    change MulOpposite.op (Algebra.lsmul k k M (algebraMap k Rᵐᵒᵖ c)) = _
    rw [AlgHom.commutes]; rfl

@[simp, grind =]
lemma rightSmulOpAlgHom_apply (r : R) :
    rightSmulOpAlgHom k R M r = MulOpposite.op (Algebra.lsmul k k M (MulOpposite.op r)) := rfl

/-- Opposite-algebra representation
$R_{\mathrm{MRB}}\langle Q_\Omega\rangle \to \mathrm{End}_k(M)^{\mathrm{op}}$ induced by a right
$(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$. -/
def IsRightMRBModule.toOperatorEndOpAlgHom (hM : IsRightMRBModule wt P mOp) :
    MRBOperatorRing wt P →ₐ[k] (Module.End k M)ᵐᵒᵖ :=
  MRBOperatorRing.liftAlgHom (rightSmulOpAlgHom k R M) (fun ω ↦ MulOpposite.op (mOp ω))
    fun α β r ↦ by
      apply MulOpposite.unop_injective; ext m
      simpa only [rightSmulOpAlgHom_apply, MulOpposite.unop_add, MulOpposite.unop_mul,
        MulOpposite.unop_smul, MulOpposite.unop_op, LinearMap.add_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, Algebra.lsmul_coe] using IsRightMRBModule.op_smul hM α β r m

@[simp, grind =]
lemma IsRightMRBModule.toOperatorEndOpAlgHom_ofRing (hM : IsRightMRBModule wt P mOp) (r : R) :
    IsRightMRBModule.toOperatorEndOpAlgHom hM (MRBOperatorRing.ofRing r) =
      MulOpposite.op (Algebra.lsmul k k M (MulOpposite.op r)) :=
  MRBOperatorRing.liftAlgHom_ofRing _ _ _ r

/-- Action of `(toOperatorEndOpAlgHom hM (ofRing r)).unop` on an element of $M$. -/
@[grind =]
lemma IsRightMRBModule.unop_toOperatorEndOpAlgHom_ofRing_apply
    (hM : IsRightMRBModule wt P mOp) (r : R) (m : M) :
    (IsRightMRBModule.toOperatorEndOpAlgHom hM (MRBOperatorRing.ofRing r)).unop m =
      MulOpposite.op r • m := by
  rw [IsRightMRBModule.toOperatorEndOpAlgHom_ofRing, MulOpposite.unop_op, Algebra.lsmul_coe]

@[simp, grind =]
lemma IsRightMRBModule.toOperatorEndOpAlgHom_qVar (hM : IsRightMRBModule wt P mOp) (ω : Ω) :
    IsRightMRBModule.toOperatorEndOpAlgHom hM (MRBOperatorRing.qVar ω) =
      MulOpposite.op (mOp ω) :=
  MRBOperatorRing.liftAlgHom_qVar _ _ _ ω

/-- Action of `(toOperatorEndOpAlgHom hM (qVar ω)).unop` on an element of $M$. -/
@[grind =]
lemma IsRightMRBModule.unop_toOperatorEndOpAlgHom_qVar_apply
    (hM : IsRightMRBModule wt P mOp) (ω : Ω) (m : M) :
    (IsRightMRBModule.toOperatorEndOpAlgHom hM (MRBOperatorRing.qVar ω)).unop m = mOp ω m := by
  rw [IsRightMRBModule.toOperatorEndOpAlgHom_qVar, MulOpposite.unop_op]

/-- Right `MRBOperatorRing wt P`-module structure (`Module (MRBOperatorRing wt P)ᵐᵒᵖ M`) induced by
a right $(R, P_\Omega)$-module. -/
@[instance_reducible]
def IsRightMRBModule.toOperatorRingOpModule (hM : IsRightMRBModule wt P mOp) :
    Module (MRBOperatorRing wt P)ᵐᵒᵖ M :=
  Module.compHom M (AlgHom.opComm (IsRightMRBModule.toOperatorEndOpAlgHom hM)).toRingHom

@[simp]
lemma IsRightMRBModule.toOperatorRingOpModule_ofRing_smul
    (hM : IsRightMRBModule wt P mOp) (r : R) (m : M) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     MulOpposite.op (MRBOperatorRing.ofRing (wt := wt) (P := P) r) • m) =
      MulOpposite.op r • m :=
  IsRightMRBModule.unop_toOperatorEndOpAlgHom_ofRing_apply hM r m

@[simp]
lemma IsRightMRBModule.toOperatorRingOpModule_qVar_smul
    (hM : IsRightMRBModule wt P mOp) (ω : Ω) (m : M) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     MulOpposite.op (MRBOperatorRing.qVar (wt := wt) (P := P) ω) • m) = mOp ω m :=
  IsRightMRBModule.unop_toOperatorEndOpAlgHom_qVar_apply hM ω m

/-- Scalar-tower compatibility between `Module k M` and `hM.toOperatorRingOpModule`. -/
theorem IsRightMRBModule.toOperatorRingOpModule_isScalarTower (hM : IsRightMRBModule wt P mOp) :
    let _ := IsRightMRBModule.toOperatorRingOpModule hM
    IsScalarTower k (MRBOperatorRing wt P)ᵐᵒᵖ M := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  refine IsScalarTower.of_algebraMap_smul fun c m ↦ ?_
  change (AlgHom.opComm (IsRightMRBModule.toOperatorEndOpAlgHom hM)
    (algebraMap k (MRBOperatorRing wt P)ᵐᵒᵖ c)) m = c • m
  rw [AlgHom.commutes]; rfl

end RightToOperator

namespace MRBOperatorRing

section RightFromOperator

variable {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- Restriction of scalars of a right `MRBOperatorRing wt P`-module $M$ to $R^{\mathrm{op}}$. -/
@[instance_reducible]
def toRightRingModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type*)
    [AddCommGroup M] [Module (MRBOperatorRing wt P)ᵐᵒᵖ M] : Module Rᵐᵒᵖ M :=
  Module.compHom M (ofRing (wt := wt) (P := P)).op.toRingHom

/-- Restriction of scalars of a right `MRBOperatorRing wt P`-module $M$ to $k$. -/
@[instance_reducible]
def toRightBaseModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type*)
    [AddCommGroup M] [Module (MRBOperatorRing wt P)ᵐᵒᵖ M] : Module k M :=
  Module.compHom M (algebraMap k (MRBOperatorRing wt P)ᵐᵒᵖ)

/-- Scalar-tower compatibility for `toRightBaseModule` over `(MRBOperatorRing wt P)ᵐᵒᵖ`. -/
theorem isScalarTower_toRightBaseModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type*)
    [AddCommGroup M] [Module (MRBOperatorRing wt P)ᵐᵒᵖ M] :
    let _ := toRightBaseModule wt P M
    IsScalarTower k (MRBOperatorRing wt P)ᵐᵒᵖ M := by
  let _ := toRightBaseModule wt P M
  exact IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Scalar-tower compatibility between a compatible $k$-action and `toRightRingModule`. -/
theorem isScalarTower_toRightRingModule (wt : Ω → k) (P : Ω → R →ₗ[k] R) (M : Type*)
    [AddCommGroup M] [Module k M] [Module (MRBOperatorRing wt P)ᵐᵒᵖ M]
    [IsScalarTower k (MRBOperatorRing wt P)ᵐᵒᵖ M] :
    let _ := toRightRingModule wt P M
    IsScalarTower k Rᵐᵒᵖ M := by
  let _ := toRightRingModule wt P M
  refine ⟨fun c r m ↦ ?_⟩
  change (ofRing (wt := wt) (P := P)).op (c • r) • m =
    c • ((ofRing (wt := wt) (P := P)).op r • m)
  rw [map_smul, smul_assoc]

end RightFromOperator

end MRBOperatorRing

section RightModuleFromRing

variable {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]
  (wt : Ω → k) (P : Ω → R →ₗ[k] R)
  {M : Type*} [AddCommGroup M] [Module k M] [instAM : Module (MRBOperatorRing wt P)ᵐᵒᵖ M]
  [IsScalarTower k (MRBOperatorRing wt P)ᵐᵒᵖ M]

/-- Operator family $\mathfrak{m}_\omega(m) = m \cdot Q_\omega$ on any right
`MRBOperatorRing wt P`-module $M$. -/
def rightOperatorFromRing (ω : Ω) : M →ₗ[k] M :=
  Algebra.lsmul k k M (MulOpposite.op (MRBOperatorRing.qVar (wt := wt) (P := P) ω))

lemma rightOperatorFromRing_def (ω : Ω) :
    rightOperatorFromRing wt P (M := M) ω =
      Algebra.lsmul k k M (MulOpposite.op (MRBOperatorRing.qVar (wt := wt) (P := P) ω)) := rfl

@[simp, grind =]
lemma rightOperatorFromRing_apply (ω : Ω) (m : M) :
    rightOperatorFromRing wt P ω m =
      MulOpposite.op (MRBOperatorRing.qVar (wt := wt) (P := P) ω) • m := rfl

/-- Every right $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$-module $M$ becomes a right
$(R, P_\Omega)$-module under `MRBOperatorRing.toRightRingModule` and
`rightOperatorFromRing wt P`. -/
theorem isRightMRBModule_rightOperatorFromRing :
    let _ := MRBOperatorRing.toRightRingModule wt P M
    IsRightMRBModule wt P (rightOperatorFromRing wt P (M := M)) := by
  let _ := MRBOperatorRing.toRightRingModule wt P M
  have hsmul : ∀ (r : R) (u : M), MulOpposite.op r • u =
      MulOpposite.op (MRBOperatorRing.ofRing (wt := wt) (P := P) r) • u := fun _ _ ↦ rfl
  rw [isRightMRBModule_iff]; intro α β x m; simp only [rightOperatorFromRing_apply, hsmul]
  have h := congr_arg (fun a ↦ MulOpposite.op a • m)
    (MRBOperatorRing.ofRing_apply_mul_qVar (wt := wt) (P := P) α β x)
  simpa only [MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_smul, add_smul, mul_smul,
    smul_assoc] using h

/-- Round-trip identity: the opposite-algebra representation induced by
`isRightMRBModule_rightOperatorFromRing` coincides with `rightSmulOpAlgHom`. -/
theorem toOperatorEndOpAlgHom_rightOperatorFromRing :
    (let _ := MRBOperatorRing.toRightRingModule wt P M
     have _ := MRBOperatorRing.isScalarTower_toRightRingModule wt P M
     IsRightMRBModule.toOperatorEndOpAlgHom (isRightMRBModule_rightOperatorFromRing wt P (M := M)))
      = rightSmulOpAlgHom k (MRBOperatorRing wt P) M := by
  let _ := MRBOperatorRing.toRightRingModule wt P M
  have _ := MRBOperatorRing.isScalarTower_toRightRingModule wt P M
  refine MRBOperatorRing.algHom_ext (fun _ ↦ ?_) (fun _ ↦ ?_)
  · apply MulOpposite.unop_injective; ext m; simp; rfl
  · apply MulOpposite.unop_injective; ext m; simp

/-- Round-trip identity: re-forming `toOperatorRingOpModule` from
`isRightMRBModule_rightOperatorFromRing` recovers `Module (MRBOperatorRing wt P)ᵐᵒᵖ M`. -/
theorem toOperatorRingOpModule_rightOperatorFromRing :
    (let _ := MRBOperatorRing.toRightRingModule wt P M
     have _ := MRBOperatorRing.isScalarTower_toRightRingModule wt P M
     IsRightMRBModule.toOperatorRingOpModule
       (isRightMRBModule_rightOperatorFromRing wt P (M := M))) = instAM := by
  let _ := MRBOperatorRing.toRightRingModule wt P M
  have _ := MRBOperatorRing.isScalarTower_toRightRingModule wt P M
  refine Module.ext' _ _ fun a m ↦ ?_
  induction a using MulOpposite.rec' with
  | h a =>
    change (IsRightMRBModule.toOperatorEndOpAlgHom
      (isRightMRBModule_rightOperatorFromRing wt P (M := M)) a).unop m = MulOpposite.op a • m
    rw [toOperatorEndOpAlgHom_rightOperatorFromRing]; rfl

end RightModuleFromRing

section RightRoundTrip

variable {k R Ω M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [instkM : Module k M] [instRM : Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}

/-- Round-trip identity: restricting `hM.toOperatorRingOpModule` back to $R^{\mathrm{op}}$ recovers
`Module Rᵐᵒᵖ M`. -/
theorem toRightRingModule_toOperatorRingOpModule (hM : IsRightMRBModule wt P mOp) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     MRBOperatorRing.toRightRingModule wt P M) = instRM := by
  refine Module.ext' _ _ fun r m ↦ ?_
  induction r using MulOpposite.rec' with
  | h r => exact IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM r m

/-- Round-trip identity: restricting `hM.toOperatorRingOpModule` back to $k$ recovers
`Module k M`. -/
theorem toRightBaseModule_toOperatorRingOpModule (hM : IsRightMRBModule wt P mOp) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     MRBOperatorRing.toRightBaseModule wt P M) = instkM := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hM
  exact Module.ext' _ _ fun c m ↦ IsScalarTower.algebraMap_smul (MRBOperatorRing wt P)ᵐᵒᵖ c m

/-- Round-trip identity: forming `rightOperatorFromRing` on `hM.toOperatorRingOpModule` recovers
`mOp`. -/
theorem rightOperatorFromRing_toOperatorRingOpModule (hM : IsRightMRBModule wt P mOp) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hM
     rightOperatorFromRing wt P (M := M)) = mOp := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hM
  ext ω m; exact IsRightMRBModule.toOperatorRingOpModule_qVar_smul hM ω m

end RightRoundTrip

section RightMorphisms

variable {k R Ω M N : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N] [IsScalarTower k Rᵐᵒᵖ N]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}

/-- Promote a `RightMRBHom` to a right `MRBOperatorRing wt P`-linear map. -/
def IsRightMRBModule.toOperatorOpLinearMap
    (hM : IsRightMRBModule wt P mOp) (hN : IsRightMRBModule wt P nOp)
    (f : RightMRBHom R mOp nOp) :
    let _ := IsRightMRBModule.toOperatorRingOpModule hM
    let _ := IsRightMRBModule.toOperatorRingOpModule hN
    M →ₗ[(MRBOperatorRing wt P)ᵐᵒᵖ] N := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  let _ := IsRightMRBModule.toOperatorRingOpModule hN
  refine { toFun := f, map_add' := map_add f, map_smul' := fun a m ↦ ?_ }
  simp only [RingHom.id_apply]
  induction a using MulOpposite.rec' with
  | h a =>
    have hgen : ∀ x : M, f ((IsRightMRBModule.toOperatorEndOpAlgHom hM a).unop x) =
        (IsRightMRBModule.toOperatorEndOpAlgHom hN a).unop (f x) := by
      induction a using MRBOperatorRing.induction_on with
      | ofRing _ =>
        intro x; simp only [IsRightMRBModule.unop_toOperatorEndOpAlgHom_ofRing_apply, map_smul]
      | qVar _ =>
        intro x; simp only [IsRightMRBModule.unop_toOperatorEndOpAlgHom_qVar_apply, f.map_op]
      | add _ _ ha hb =>
        intro x; simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, ha x, hb x]
      | mul _ _ ha hb =>
        intro x; simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp, hb _, ha x]
    exact hgen m

/-- Convert an `(MRBOperatorRing wt P)ᵐᵒᵖ`-linear map back to a `RightMRBHom`. -/
def IsRightMRBModule.ofOperatorOpLinearMap
    (hM : IsRightMRBModule wt P mOp) (hN : IsRightMRBModule wt P nOp) :
    let _ := IsRightMRBModule.toOperatorRingOpModule hM
    let _ := IsRightMRBModule.toOperatorRingOpModule hN
    (M →ₗ[(MRBOperatorRing wt P)ᵐᵒᵖ] N) → RightMRBHom R mOp nOp := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  let _ := IsRightMRBModule.toOperatorRingOpModule hN
  exact fun g ↦
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r m ↦ by
        simp only [RingHom.id_apply]
        induction r using MulOpposite.rec' with
        | h r =>
          simpa only [IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM,
            IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hN] using
            g.map_smul (MulOpposite.op (MRBOperatorRing.ofRing (wt := wt) (P := P) r)) m
      map_op' := fun ω m ↦ by
        simpa only [IsRightMRBModule.toOperatorRingOpModule_qVar_smul hM,
          IsRightMRBModule.toOperatorRingOpModule_qVar_smul hN] using
          g.map_smul (MulOpposite.op (MRBOperatorRing.qVar (wt := wt) (P := P) ω)) m }

/-- A map $f : M \to N$ underlies a `RightMRBHom` iff it underlies an `(MRBOperatorRing wt P)ᵐᵒᵖ`-
linear map for the induced module structures. -/
theorem IsRightMRBModule.exists_rightMRBHom_iff_exists_operatorOpLinearMap
    (hM : IsRightMRBModule wt P mOp) (hN : IsRightMRBModule wt P nOp) (f : M → N) :
    let _ := IsRightMRBModule.toOperatorRingOpModule hM
    let _ := IsRightMRBModule.toOperatorRingOpModule hN
    (∃ φ : RightMRBHom R mOp nOp, ⇑φ = f) ↔
      ∃ ψ : M →ₗ[(MRBOperatorRing wt P)ᵐᵒᵖ] N, ⇑ψ = f := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  let _ := IsRightMRBModule.toOperatorRingOpModule hN
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨IsRightMRBModule.toOperatorOpLinearMap hM hN φ, hφ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨IsRightMRBModule.ofOperatorOpLinearMap hM hN ψ, hψ⟩⟩

/-- $k$-linear isomorphism between `RightMRBHom R mOp nOp` and
`M →ₗ[(MRBOperatorRing wt P)ᵐᵒᵖ] N`. -/
def rightMRBHomEquivOperatorLinearMap
    (hM : IsRightMRBModule wt P mOp) (hN : IsRightMRBModule wt P nOp) :
    let _ := IsRightMRBModule.toOperatorRingOpModule hM
    let _ := IsRightMRBModule.toOperatorRingOpModule hN
    have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hN
    RightMRBHom R mOp nOp ≃ₗ[k] (M →ₗ[(MRBOperatorRing wt P)ᵐᵒᵖ] N) := by
  let _ := IsRightMRBModule.toOperatorRingOpModule hM
  let _ := IsRightMRBModule.toOperatorRingOpModule hN
  have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hN
  exact
    { toFun := IsRightMRBModule.toOperatorOpLinearMap hM hN
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      invFun := IsRightMRBModule.ofOperatorOpLinearMap hM hN
      left_inv := fun _ ↦ RightMRBHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

lemma rightMRBHomEquivOperatorLinearMap_apply
    (hM : IsRightMRBModule wt P mOp) (hN : IsRightMRBModule wt P nOp)
    (f : RightMRBHom R mOp nOp) (m : M) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     let _ := IsRightMRBModule.toOperatorRingOpModule hN
     have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hN
     rightMRBHomEquivOperatorLinearMap hM hN f m) = f m := rfl

lemma rightMRBHomEquivOperatorLinearMap_symm_apply
    (hM : IsRightMRBModule wt P mOp) (hN : IsRightMRBModule wt P nOp)
    (g : let _ := IsRightMRBModule.toOperatorRingOpModule hM
      let _ := IsRightMRBModule.toOperatorRingOpModule hN
      M →ₗ[(MRBOperatorRing wt P)ᵐᵒᵖ] N) (m : M) :
    (let _ := IsRightMRBModule.toOperatorRingOpModule hM
     let _ := IsRightMRBModule.toOperatorRingOpModule hN
     have _ := IsRightMRBModule.toOperatorRingOpModule_isScalarTower hN
     (rightMRBHomEquivOperatorLinearMap hM hN).symm g m) = g m := rfl

end RightMorphisms

/-! ### Non-commutative multi-operator benchmark checks -/

section Benchmarks

/-- In any multiple Rota–Baxter algebra $(R, P_\Omega)$, distinct operators $P_\alpha \neq P_\beta$
yield distinct formal operator generators $Q_\alpha \neq Q_\beta$ in `MRBOperatorRing wt P`. -/
theorem IsMultipleRotaBaxterAlgebra.qVar_ne_qVar_of_ne
    {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} (hP : IsMultipleRotaBaxterAlgebra wt P)
    {α β : Ω} (hne : P α ≠ P β) :
    MRBOperatorRing.qVar (wt := wt) (P := P) α ≠ MRBOperatorRing.qVar β := by
  intro hq; apply hne
  have h := congr_arg (IsLeftMRBModule.toOperatorEndAlgHom hP.isLeftMRBModule_self) hq
  simpa only [IsLeftMRBModule.toOperatorEndAlgHom_qVar] using h

/-- In any multiple Rota–Baxter algebra $(R, P_\Omega)$, a nonzero operator $P_\omega \neq 0$ yields
a nonzero formal operator generator $Q_\omega \neq 0$ in `MRBOperatorRing wt P`. -/
theorem IsMultipleRotaBaxterAlgebra.qVar_ne_zero_of_ne_zero
    {k R Ω : Type*} [CommRing k] [Ring R] [Algebra k R]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} (hP : IsMultipleRotaBaxterAlgebra wt P)
    {ω : Ω} (hne : P ω ≠ 0) :
    MRBOperatorRing.qVar (wt := wt) (P := P) ω ≠ 0 := by
  intro hq; apply hne
  have h := congr_arg (IsLeftMRBModule.toOperatorEndAlgHom hP.isLeftMRBModule_self) hq
  simpa only [IsLeftMRBModule.toOperatorEndAlgHom_qVar, map_zero] using h

/-- Non-commutativity of `MRBOperatorRing benchmarkWeight1 benchmarkOp1` over $\mathbb{Z}$. -/
theorem benchmarkOperatorRing_noncomm :
    ∃ a b : MRBOperatorRing benchmarkWeight1 benchmarkOp1, a * b ≠ b * a := by
  obtain ⟨x, y, hxy⟩ := benchmarkAlg1_noncomm
  refine ⟨MRBOperatorRing.ofRing x, MRBOperatorRing.ofRing y, fun h ↦ hxy ?_⟩
  apply MRBOperatorRing.ofRing_injective (wt := benchmarkWeight1) (P := benchmarkOp1)
  simpa only [map_mul] using h

/-- Distinctness of `qVar false` and `qVar true` in
`MRBOperatorRing benchmarkWeight1 benchmarkOp1`. -/
theorem benchmarkOperatorRing_qVar_false_ne_true :
    MRBOperatorRing.qVar (wt := benchmarkWeight1) (P := benchmarkOp1) false ≠
      MRBOperatorRing.qVar true :=
  isMultipleRotaBaxterAlgebra_benchmarkOp1.qVar_ne_qVar_of_ne benchmarkOp1_false_ne_true

/-- Non-vanishing of `qVar false` in `MRBOperatorRing benchmarkWeight1 benchmarkOp1`. -/
theorem benchmarkOperatorRing_qVar_false_ne_zero :
    MRBOperatorRing.qVar (wt := benchmarkWeight1) (P := benchmarkOp1) false ≠ 0 :=
  isMultipleRotaBaxterAlgebra_benchmarkOp1.qVar_ne_zero_of_ne_zero benchmarkOp1_false_ne_zero

/-- Distinctness of `barOp ... false` and `barOp ... true` on
`MRBOperatorRing benchmarkWeight1 benchmarkOp1`. -/
theorem benchmarkOperatorRing_barOp_false_ne_true :
    MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1 false ≠
      MRBOperatorRing.barOp benchmarkWeight1 benchmarkOp1 true := by
  intro h; apply benchmarkOperatorRing_qVar_false_ne_true
  have h1 := congr_arg (· 1) h
  simpa only [MRBOperatorRing.barOp_apply, mul_one] using h1

end Benchmarks

end Papers.arxiv_2504_16643

end
