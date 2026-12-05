module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import PaperLib.AlgebraicGeometry.Toric.OrbitClosure
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive

/-!
# Toric Points, Zariski Topology, and Torus Orbits

Core affine toric definitions for the formalization of Nistiuk and Zaitseva,
*Root monoids and active algebraic groups* (`arXiv:2510.16638`), built on canonical
`TauCeti.Toric` lattice cones, dual semigroups, and Mathlib monoid algebras.

## Main declarations

- **Toric coordinate rings and $K$-points**: `ToricRing`, `ToricPoint`, `charMonomial`,
  `toricPoint_ext`, `toricPointEquiv`, `restrictToricPoint`.
- **Zariski topology**: `zariskiZeroLocus`, `IsZariskiClosed`, `vanishingIdeal`,
  `zariskiClosure`, `toricPointToPrimeSpectrum`.
- **Torus actions, orbits, closures, and open face charts**: `LatticeTorus`, `torusActPoint`,
  `oneParamSubgroup`, `faceSubtorus`, `distinguishedPoint`, `torusOrbit`, `torusOrbitClosure`,
  `faceOpenSubset`.
-/

public section

open TauCeti.Toric

namespace Papers.arxiv_2510_16638

section ToricPoints

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The coordinate ring $K[S_\sigma] = \bigoplus_{u \in S_\sigma} K \chi^u$ of the affine toric
variety $X_\sigma$ over a commutative semiring $K$. -/
abbrev ToricRing (K : Type*) [CommSemiring K] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) : Type _ :=
  AddMonoidAlgebra K (dualSemigroup hi σ)

/-- The type of $K$-valued points $X_\sigma(K) = \mathrm{Hom}_{K\text{-Alg}}(K[S_\sigma], K)$,
identifying points of $X_\sigma$ with semigroup homomorphisms $S_\sigma \to K$. -/
abbrev ToricPoint (K : Type*) [CommSemiring K] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) : Type _ :=
  ToricRing K hi σ →ₐ[K] K

/-- The character monomial $\chi^u \in K[S_\sigma]$ attached to $u \in S_\sigma$. -/
noncomputable def charMonomial (K : Type*) [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (u : dualSemigroup hi σ) : ToricRing K hi σ :=
  AddMonoidAlgebra.single u (1 : K)

/-- Definitional unfolding of `charMonomial`. -/
theorem charMonomial_def (K : Type*) [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (u : dualSemigroup hi σ) :
    charMonomial K u = AddMonoidAlgebra.single u (1 : K) := by
  rfl

@[simp]
theorem charMonomial_zero (K : Type*) [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} :
    charMonomial K (0 : dualSemigroup hi σ) = 1 := by
  rfl

@[simp]
theorem charMonomial_add (K : Type*) [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (u v : dualSemigroup hi σ) :
    charMonomial K (u + v) = charMonomial K u * charMonomial K v := by
  simp [charMonomial_def, AddMonoidAlgebra.single_mul_single]

@[simp]
theorem charMonomial_nsmul (K : Type*) [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (n : ℕ) (u : dualSemigroup hi σ) :
    charMonomial K (n • u) = (charMonomial K u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_nsmul, one_nsmul, charMonomial_add, ih, pow_succ]

/-- Extensionality for $K$-algebra homomorphisms out of `ToricRing K hi σ`. -/
theorem toricRing_algHom_ext {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} {f g : ToricRing K hi σ →ₐ[K] A}
    (h : ∀ u : dualSemigroup hi σ, f (charMonomial K u) = g (charMonomial K u)) :
    f = g := by
  apply AddMonoidAlgebra.algHom_ext
  · intro u
    simpa [charMonomial_def] using h u
  · ext

/-- Extensionality for $K$-points of $X_\sigma$: two points coincide iff they agree on all
character monomials $\chi^u$ for $u \in S_\sigma$. -/
theorem toricPoint_ext {K : Type*} [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} {x y : ToricPoint K hi σ}
    (h : ∀ u : dualSemigroup hi σ, x (charMonomial K u) = y (charMonomial K u)) :
    x = y :=
  toricRing_algHom_ext h

/-- Equivalence between $K$-points of $X_\sigma$ and multiplicative monoid homomorphisms
$S_\sigma \to K$. -/
noncomputable def toricPointEquiv (K : Type*) [CommSemiring K] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) :
    (Multiplicative (dualSemigroup hi σ) →* K) ≃ ToricPoint K hi σ :=
  AddMonoidAlgebra.lift K K (dualSemigroup hi σ)

/-- Definitional unfolding of `toricPointEquiv`. -/
theorem toricPointEquiv_def (K : Type*) [CommSemiring K] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) :
    toricPointEquiv K hi σ = AddMonoidAlgebra.lift K K (dualSemigroup hi σ) := by
  rfl

@[simp]
theorem toricPointEquiv_apply_charMonomial {K : Type*} [CommSemiring K]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    (f : Multiplicative (dualSemigroup hi σ) →* K) (u : dualSemigroup hi σ) :
    toricPointEquiv K hi σ f (charMonomial K u) = f (Multiplicative.ofAdd u) := by
  simp [toricPointEquiv_def, charMonomial_def]

@[simp]
theorem toricPointEquiv_symm_apply {K : Type*} [CommSemiring K]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    (x : ToricPoint K hi σ) (u : dualSemigroup hi σ) :
    (toricPointEquiv K hi σ).symm x (Multiplicative.ofAdd u) = x (charMonomial K u) := by
  simp [toricPointEquiv_def, charMonomial_def]

/-- Restriction of a point of $X_\tau$ along the inclusion $S_\sigma \subseteq S_\tau$ for
$\tau \le \sigma$. -/
noncomputable def restrictToricPoint {K : Type*} [CommSemiring K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} (hτ : τ ≤ σ) (x : ToricPoint K hi τ) : ToricPoint K hi σ :=
  x.comp (AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ)))

/-- Definitional unfolding of `restrictToricPoint`. -/
theorem restrictToricPoint_def {K : Type*} [CommSemiring K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} (hτ : τ ≤ σ) (x : ToricPoint K hi τ) :
    restrictToricPoint hτ x =
      x.comp (AddMonoidAlgebra.mapDomainAlgHom K K
        (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ))) := by
  rfl

@[simp]
theorem restrictToricPoint_charMonomial {K : Type*} [CommSemiring K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} (hτ : τ ≤ σ) (x : ToricPoint K hi τ)
    (u : dualSemigroup hi σ) :
    restrictToricPoint hτ x (charMonomial K u) =
      x (charMonomial K ⟨u.1, dualSemigroup_anti hi hτ u.2⟩) := by
  simp [restrictToricPoint_def, charMonomial_def]
  rfl

/-- Linear map out of `ToricRing K hi σ` specified by its values on character monomials
$\chi^u$. -/
noncomputable def toricRingLinear {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    (f : dualSemigroup hi σ → M) : ToricRing K hi σ →ₗ[K] M where
  toFun a := a.coeff.sum fun u c => c • f u
  map_add' a b := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro u; simp
    · intro u c₁ c₂; rw [add_smul]
  map_smul' r a := by
    rw [AddMonoidAlgebra.coeff_smul,
      Finsupp.sum_smul_index' (h := fun u c => c • f u) (fun _ => zero_smul K _)]
    simp only [Finsupp.sum, Finset.smul_sum, smul_smul, smul_eq_mul, RingHom.id_apply]

@[simp]
theorem toricRingLinear_single {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    (f : dualSemigroup hi σ → M) (u : dualSemigroup hi σ) (c : K) :
    toricRingLinear f (AddMonoidAlgebra.single u c) = c • f u := by
  change (AddMonoidAlgebra.single u c).coeff.sum (fun u c => c • f u) = c • f u
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (h := fun u c => c • f u) (zero_smul K _)]

@[simp]
theorem toricRingLinear_charMonomial {K M : Type*} [CommSemiring K] [AddCommMonoid M]
    [Module K M] {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    (f : dualSemigroup hi σ → M) (u : dualSemigroup hi σ) :
    toricRingLinear f (charMonomial K u) = f u := by
  rw [charMonomial_def, toricRingLinear_single, one_smul]

/-- Linear induction principle on `ToricRing K hi σ`. -/
theorem toricRing_induction_linear {K : Type*} [CommSemiring K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} {P : ToricRing K hi σ → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ (u : dualSemigroup hi σ) (c : K), P (AddMonoidAlgebra.single u c))
    (a : ToricRing K hi σ) : P a :=
  AddMonoidAlgebra.induction_linear a h0 hadd hsingle

end ToricPoints

section ZariskiTopology

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable {K : Type*} [CommRing K] {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}

/-- The Zariski zero locus $V(I) \subseteq X_\sigma(K)$ of an ideal
$I \trianglelefteq K[S_\sigma]$. -/
def zariskiZeroLocus (I : Ideal (ToricRing K hi σ)) : Set (ToricPoint K hi σ) :=
  {x | ∀ f ∈ I, x f = 0}

/-- Definitional unfolding of `zariskiZeroLocus`. -/
theorem zariskiZeroLocus_def (I : Ideal (ToricRing K hi σ)) :
    zariskiZeroLocus I = {x | ∀ f ∈ I, x f = 0} := by
  rfl

@[simp]
theorem mem_zariskiZeroLocus_iff {I : Ideal (ToricRing K hi σ)} {x : ToricPoint K hi σ} :
    x ∈ zariskiZeroLocus I ↔ ∀ f ∈ I, x f = 0 := by
  rfl

/-- A subset $S \subseteq X_\sigma(K)$ is Zariski-closed if $S = V(I)$ for some ideal
$I \trianglelefteq K[S_\sigma]$. -/
def IsZariskiClosed (S : Set (ToricPoint K hi σ)) : Prop :=
  ∃ I : Ideal (ToricRing K hi σ), S = zariskiZeroLocus I

/-- Definitional unfolding of `IsZariskiClosed`. -/
theorem isZariskiClosed_iff {S : Set (ToricPoint K hi σ)} :
    IsZariskiClosed S ↔ ∃ I : Ideal (ToricRing K hi σ), S = zariskiZeroLocus I := by
  rfl

theorem isZariskiClosed_zariskiZeroLocus (I : Ideal (ToricRing K hi σ)) :
    IsZariskiClosed (zariskiZeroLocus I) :=
  ⟨I, rfl⟩

/-- The vanishing ideal $I(S) = \{f \in K[S_\sigma] \mid \forall x \in S,\ f(x) = 0\}$ of a subset
$S \subseteq X_\sigma(K)$. -/
def vanishingIdeal (S : Set (ToricPoint K hi σ)) : Ideal (ToricRing K hi σ) where
  carrier := {f | ∀ x ∈ S, x f = 0}
  add_mem' {a b} ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' x _ := map_zero x
  smul_mem' c {a} ha x hx := by simp [ha x hx]

/-- Definitional unfolding of `vanishingIdeal`. -/
theorem vanishingIdeal_def (S : Set (ToricPoint K hi σ)) :
    (vanishingIdeal S : Set (ToricRing K hi σ)) = {f | ∀ x ∈ S, x f = 0} := by
  rfl

@[simp]
theorem mem_vanishingIdeal_iff {S : Set (ToricPoint K hi σ)} {f : ToricRing K hi σ} :
    f ∈ vanishingIdeal S ↔ ∀ x ∈ S, x f = 0 := by
  rfl

/-- The Zariski closure $\overline{S} = V(I(S))$ of a subset $S \subseteq X_\sigma(K)$. -/
def zariskiClosure (S : Set (ToricPoint K hi σ)) : Set (ToricPoint K hi σ) :=
  zariskiZeroLocus (vanishingIdeal S)

/-- Definitional unfolding of `zariskiClosure`. -/
theorem zariskiClosure_def (S : Set (ToricPoint K hi σ)) :
    zariskiClosure S = zariskiZeroLocus (vanishingIdeal S) := by
  rfl

theorem mem_zariskiClosure_iff {S : Set (ToricPoint K hi σ)} {x : ToricPoint K hi σ} :
    x ∈ zariskiClosure S ↔ ∀ f : ToricRing K hi σ, (∀ y ∈ S, y f = 0) → x f = 0 := by
  rfl

theorem subset_zariskiClosure (S : Set (ToricPoint K hi σ)) : S ⊆ zariskiClosure S :=
  fun x hx _ hf => hf x hx

theorem isZariskiClosed_zariskiClosure (S : Set (ToricPoint K hi σ)) :
    IsZariskiClosed (zariskiClosure S) :=
  ⟨vanishingIdeal S, rfl⟩

theorem zariskiClosure_mono {S T : Set (ToricPoint K hi σ)} (h : S ⊆ T) :
    zariskiClosure S ⊆ zariskiClosure T :=
  fun _ hx f hf => hx f (fun y hy => hf y (h hy))

theorem zariskiClosure_minimal {S T : Set (ToricPoint K hi σ)} (hST : S ⊆ T)
    (hT : IsZariskiClosed T) : zariskiClosure S ⊆ T := by
  rcases hT with ⟨I, rfl⟩
  intro x hx f hf
  exact hx f (fun y hy => hST hy f hf)

theorem zariskiClosure_eq_self_of_isZariskiClosed {S : Set (ToricPoint K hi σ)}
    (hS : IsZariskiClosed S) : zariskiClosure S = S :=
  Set.Subset.antisymm (zariskiClosure_minimal Set.Subset.rfl hS) (subset_zariskiClosure S)

/-- Embedding of $K$-points of $X_\sigma$ into Mathlib's `PrimeSpectrum` over a domain $K$. -/
noncomputable def toricPointToPrimeSpectrum [IsDomain K] (x : ToricPoint K hi σ) :
    PrimeSpectrum (ToricRing K hi σ) :=
  ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime x.toRingHom⟩

theorem mem_zariskiZeroLocus_iff_mem_primeSpectrum_zeroLocus [IsDomain K]
    (I : Ideal (ToricRing K hi σ)) (x : ToricPoint K hi σ) :
    x ∈ zariskiZeroLocus I ↔
      toricPointToPrimeSpectrum x ∈ PrimeSpectrum.zeroLocus (I : Set (ToricRing K hi σ)) := by
  simp only [mem_zariskiZeroLocus_iff, PrimeSpectrum.mem_zeroLocus, toricPointToPrimeSpectrum]
  constructor
  · intro h f hf
    exact h f hf
  · intro h f hf
    exact h hf

end ZariskiTopology

section TorusAndOrbits

/-- The algebraic torus $\mathbb{T}(K) = \mathrm{Hom}(M, K^\times)$ attached to the lattice $N$
(with dual lattice $M = \mathrm{Hom}(N, \mathbb{Z})$). -/
abbrev LatticeTorus (K : Type*) [CommRing K] (N : Type*) [AddCommGroup N] : Type _ :=
  Multiplicative (N →+ ℤ) →* Kˣ

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Action of the lattice torus $\mathbb{T}(K)$ on $K$-points of $X_\sigma$, scaling each
character $\chi^u$ by $t(u)$. -/
noncomputable def torusActPoint {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (t : LatticeTorus K N) (x : ToricPoint K hi σ) : ToricPoint K hi σ :=
  toricPointEquiv K hi σ
    { toFun := fun u => (t (Multiplicative.ofAdd (Multiplicative.toAdd u).1) : K) *
        x (charMonomial K (Multiplicative.toAdd u))
      map_one' := by
        change (t 1 : K) * x (charMonomial K 0) = 1
        simp
      map_mul' := fun u v => by
        change (t (Multiplicative.ofAdd ((Multiplicative.toAdd u).1 +
            (Multiplicative.toAdd v).1)) : K) *
            x (charMonomial K (Multiplicative.toAdd u + Multiplicative.toAdd v)) = _
        rw [ofAdd_add, map_mul, Units.val_mul, charMonomial_add, map_mul]
        ring }

@[simp]
theorem torusActPoint_charMonomial {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (t : LatticeTorus K N) (x : ToricPoint K hi σ)
    (u : dualSemigroup hi σ) :
    torusActPoint t x (charMonomial K u) = (t (Multiplicative.ofAdd u.1) : K) *
      x (charMonomial K u) := by
  simp [torusActPoint]

@[simp]
theorem torusActPoint_one {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (x : ToricPoint K hi σ) :
    torusActPoint (1 : LatticeTorus K N) x = x := by
  apply toricPoint_ext
  intro u
  simp

theorem torusActPoint_mul {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ : PointedCone ℝ V} (t₁ t₂ : LatticeTorus K N) (x : ToricPoint K hi σ) :
    torusActPoint (t₁ * t₂) x = torusActPoint t₁ (torusActPoint t₂ x) := by
  apply toricPoint_ext
  intro u
  simp [mul_assoc]

/-- The one-parameter subgroup $R_p : K^\times \to \mathbb{T}(K)$ attached to a lattice vector
$p \in N$, sending $a \in K^\times$ to the character $u \mapsto a^{\langle p, u \rangle}$. -/
def oneParamSubgroup (K : Type*) [CommRing K] (p : N) : Kˣ →* LatticeTorus K N where
  toFun a :=
    { toFun := fun u => a ^ (Multiplicative.toAdd u p)
      map_one' := by simp
      map_mul' := fun u v => by
        change a ^ ((Multiplicative.toAdd u + Multiplicative.toAdd v) p) = _
        rw [AddMonoidHom.add_apply, zpow_add] }
  map_one' := by
    ext u
    simp
  map_mul' a b := by
    ext u
    simp [mul_zpow]

@[simp]
theorem oneParamSubgroup_apply {K : Type*} [CommRing K] (p : N) (a : Kˣ) (u : N →+ ℤ) :
    oneParamSubgroup K p a (Multiplicative.ofAdd u) = a ^ (u p) := by
  rfl

/-- The subtorus $R_\tau = \langle R_{p_\rho} \mid \rho \in \mathrm{Ray}(\tau) \rangle \subseteq
\mathbb{T}(K)$ generated by the one-parameter subgroups of the primitive ray generators of a face
$\tau \preceq \sigma$. -/
noncomputable def faceSubtorus (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) :
    Subgroup (LatticeTorus K N) :=
  Subgroup.closure {t | ∃ (ρ : ToricRay τ) (a : Kˣ),
    t = oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a}

/-- Definitional unfolding of `faceSubtorus`. -/
theorem faceSubtorus_def (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) :
    faceSubtorus K hi hσ hτ =
      Subgroup.closure {t | ∃ (ρ : ToricRay τ) (a : Kˣ),
        t = oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a} := by
  rfl

theorem oneParamSubgroup_mem_faceSubtorus (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ)
    (ρ : ToricRay τ) (a : Kˣ) :
    oneParamSubgroup K (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) a ∈
      faceSubtorus K hi hσ hτ :=
  Subgroup.subset_closure ⟨ρ, a, rfl⟩

/-- The distinguished point $x_\gamma \in X_\sigma(K)$ attached to a face $\gamma \le \sigma$,
defined by $\chi^u(x_\gamma) = 1$ if $u \in \gamma^\perp \cap S_\sigma$ and $0$ otherwise
(Eq. `\eqref{tor:fun_orb}`). -/
noncomputable def distinguishedPoint (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ γ : PointedCone ℝ V) (hγ : γ ≤ σ) : ToricPoint K hi σ := by
  classical
  refine toricPointEquiv K hi σ
    { toFun := fun u =>
        if Multiplicative.toAdd u ∈ dualSemigroupPerp hi σ γ then (1 : K) else 0
      map_one' := by
        change (if (0 : dualSemigroup hi σ) ∈ dualSemigroupPerp hi σ γ then (1 : K) else 0) = 1
        simp [zero_mem]
      map_mul' := fun u v => ?_ }
  change (if Multiplicative.toAdd u + Multiplicative.toAdd v ∈ dualSemigroupPerp hi σ γ
      then (1 : K) else 0) =
    (if Multiplicative.toAdd u ∈ dualSemigroupPerp hi σ γ then (1 : K) else 0) *
      (if Multiplicative.toAdd v ∈ dualSemigroupPerp hi σ γ then (1 : K) else 0)
  have hsat := addSaturated_dualSemigroupPerp hi hγ
  by_cases hu : Multiplicative.toAdd u ∈ dualSemigroupPerp hi σ γ <;>
    by_cases hv : Multiplicative.toAdd v ∈ dualSemigroupPerp hi σ γ
  · simp [hu, hv, add_mem hu hv]
  · have hnot : Multiplicative.toAdd u + Multiplicative.toAdd v ∉ dualSemigroupPerp hi σ γ :=
      fun h => hv (hsat h).2
    simp [hu, hv, hnot]
  · have hnot : Multiplicative.toAdd u + Multiplicative.toAdd v ∉ dualSemigroupPerp hi σ γ :=
      fun h => hu (hsat h).1
    simp [hu, hv, hnot]
  · have hnot : Multiplicative.toAdd u + Multiplicative.toAdd v ∉ dualSemigroupPerp hi σ γ :=
      fun h => hu (hsat h).1
    simp [hu, hv, hnot]

/-- Evaluation of `distinguishedPoint` on character monomials (Eq. `\eqref{tor:fun_orb}`). -/
theorem distinguishedPoint_charMonomial {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} (hγ : γ ≤ σ) (u : dualSemigroup hi σ)
    [DecidablePred (· ∈ dualSemigroupPerp hi σ γ)] :
    distinguishedPoint K hi σ γ hγ (charMonomial K u) =
      if u ∈ dualSemigroupPerp hi σ γ then 1 else 0 := by
  by_cases hu : u ∈ dualSemigroupPerp hi σ γ <;> simp [distinguishedPoint, hu]

theorem distinguishedPoint_charMonomial_of_mem {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ γ : PointedCone ℝ V} (hγ : γ ≤ σ)
    {u : dualSemigroup hi σ} (hu : u ∈ dualSemigroupPerp hi σ γ) :
    distinguishedPoint K hi σ γ hγ (charMonomial K u) = 1 := by
  classical
  simpa [hu] using distinguishedPoint_charMonomial (K := K) hγ u

theorem distinguishedPoint_charMonomial_of_notMem {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ γ : PointedCone ℝ V} (hγ : γ ≤ σ)
    {u : dualSemigroup hi σ} (hu : u ∉ dualSemigroupPerp hi σ γ) :
    distinguishedPoint K hi σ γ hγ (charMonomial K u) = 0 := by
  classical
  simpa [hu] using distinguishedPoint_charMonomial (K := K) hγ u

/-- The torus orbit $O_\gamma \subseteq X_\sigma(K)$ corresponding to a face $\gamma \le \sigma$,
characterized by Eq. `\eqref{tor:fun_orb2}`: $\chi^u(x) \ne 0 \iff u \in \gamma^\perp$. -/
def torusOrbit (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ γ : PointedCone ℝ V) : Set (ToricPoint K hi σ) :=
  {x | ∀ u : dualSemigroup hi σ, u ∈ dualSemigroupPerp hi σ γ ↔ x (charMonomial K u) ≠ 0}

/-- Definitional unfolding of `torusOrbit`. -/
theorem torusOrbit_def (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ γ : PointedCone ℝ V) :
    torusOrbit K hi σ γ =
      {x | ∀ u : dualSemigroup hi σ, u ∈ dualSemigroupPerp hi σ γ ↔
        x (charMonomial K u) ≠ 0} := by
  rfl

@[simp]
theorem mem_torusOrbit_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} {x : ToricPoint K hi σ} :
    x ∈ torusOrbit K hi σ γ ↔
      ∀ u : dualSemigroup hi σ, u ∈ dualSemigroupPerp hi σ γ ↔ x (charMonomial K u) ≠ 0 := by
  rfl

theorem distinguishedPoint_mem_torusOrbit {K : Type*} [CommRing K] [Nontrivial K]
    {hi : IsIntegralLattice i} {σ γ : PointedCone ℝ V} (hγ : γ ≤ σ) :
    distinguishedPoint K hi σ γ hγ ∈ torusOrbit K hi σ γ := by
  intro u
  by_cases hu : u ∈ dualSemigroupPerp hi σ γ
  · simp [hu, distinguishedPoint_charMonomial_of_mem hγ hu]
  · simp [hu, distinguishedPoint_charMonomial_of_notMem hγ hu]

theorem torusActPoint_mem_torusOrbit_iff {K : Type*} [Field K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} (t : LatticeTorus K N) {x : ToricPoint K hi σ} :
    torusActPoint t x ∈ torusOrbit K hi σ γ ↔ x ∈ torusOrbit K hi σ γ := by
  simp only [mem_torusOrbit_iff, torusActPoint_charMonomial]
  refine forall_congr' fun u => ?_
  have ht : (t (Multiplicative.ofAdd u.1) : K) ≠ 0 := Units.ne_zero _
  simp [ht]

/-- The orbit closure $\overline{O_\gamma} = V(I_{\sigma,\gamma}) \subseteq X_\sigma(K)$ cut out
by the orbit ideal `TauCeti.Toric.orbitIdeal`. -/
noncomputable def torusOrbitClosure (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ γ : PointedCone ℝ V) : Set (ToricPoint K hi σ) :=
  zariskiZeroLocus (orbitIdeal K hi σ γ)

/-- Definitional unfolding of `torusOrbitClosure`. -/
theorem torusOrbitClosure_def (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ γ : PointedCone ℝ V) :
    torusOrbitClosure K hi σ γ = zariskiZeroLocus (orbitIdeal K hi σ γ) := by
  rfl

theorem isZariskiClosed_torusOrbitClosure (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ γ : PointedCone ℝ V) :
    IsZariskiClosed (torusOrbitClosure K hi σ γ) :=
  isZariskiClosed_zariskiZeroLocus _

theorem mem_torusOrbitClosure_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} (hγ : γ ≤ σ) {x : ToricPoint K hi σ} :
    x ∈ torusOrbitClosure K hi σ γ ↔
      ∀ u : dualSemigroup hi σ, u ∉ dualSemigroupPerp hi σ γ → x (charMonomial K u) = 0 := by
  constructor
  · intro hx u hu
    apply hx (charMonomial K u)
    rw [charMonomial_def, single_mem_orbitIdeal_iff K hi hγ]
    right
    simpa [mem_dualSemigroupPerp_iff] using hu
  · intro hx f hf
    rw [mem_orbitIdeal_iff K hi hγ] at hf
    have hxf : x f = f.coeff.sum (fun u c => c • x (charMonomial K u)) := by
      simpa [charMonomial_def] using AddMonoidAlgebra.lift_unique x f
    rw [hxf]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : u ∈ dualSemigroupPerp hi σ γ
    · have hc : f.coeff u = 0 := hf ⟨u, hu⟩
      simp [hc]
    · simp [hx u hu]

theorem torusOrbit_subset_torusOrbitClosure {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} (hγ : γ ≤ σ) :
    torusOrbit K hi σ γ ⊆ torusOrbitClosure K hi σ γ := by
  intro x hx
  rw [mem_torusOrbitClosure_iff hγ]
  intro u hu
  by_contra hne
  exact hu ((hx u).2 hne)

/-- The principal open subset $X_\tau \subseteq X_\sigma(K)$ corresponding to a face
$\tau \preceq \sigma$, consisting of points nonvanishing on $S_\sigma \cap \tau^\perp$. -/
def faceOpenSubset (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ τ : PointedCone ℝ V) : Set (ToricPoint K hi σ) :=
  {x | ∀ u ∈ dualSemigroupPerp hi σ τ, x (charMonomial K u) ≠ 0}

/-- Definitional unfolding of `faceOpenSubset`. -/
theorem faceOpenSubset_def (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    (σ τ : PointedCone ℝ V) :
    faceOpenSubset K hi σ τ =
      {x | ∀ u ∈ dualSemigroupPerp hi σ τ, x (charMonomial K u) ≠ 0} := by
  rfl

@[simp]
theorem mem_faceOpenSubset_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {x : ToricPoint K hi σ} :
    x ∈ faceOpenSubset K hi σ τ ↔
      ∀ u ∈ dualSemigroupPerp hi σ τ, x (charMonomial K u) ≠ 0 := by
  rfl

theorem restrictToricPoint_mem_faceOpenSubset {K : Type*} [CommRing K] [Nontrivial K]
    {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} (hτ : τ ≤ σ)
    (x : ToricPoint K hi τ) :
    restrictToricPoint hτ x ∈ faceOpenSubset K hi σ τ := by
  intro u hu hzero
  have hneg : -u.1 ∈ dualSemigroup hi τ := by
    rw [mem_dualSemigroup]
    intro y hy
    rw [map_neg, LinearMap.neg_apply, mem_dualSemigroupPerp_iff.mp hu y hy, neg_zero]
  let u' : dualSemigroup hi τ := ⟨u.1, dualSemigroup_anti hi hτ u.2⟩
  let v' : dualSemigroup hi τ := ⟨-u.1, hneg⟩
  have huv : u' + v' = 0 := by ext n; simp [u', v']
  have h1 : x (charMonomial K u') * x (charMonomial K v') = 1 := by
    rw [← map_mul, ← charMonomial_add, huv, charMonomial_zero, map_one]
  rw [restrictToricPoint_charMonomial] at hzero
  rw [hzero, zero_mul] at h1
  exact zero_ne_one h1

theorem mem_dualSemigroupPerp_iff_forall_ray {hi : IsIntegralLattice i} {σ γ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hγ : γ.IsFaceOf σ) (u : dualSemigroup hi σ) :
    u ∈ dualSemigroupPerp hi σ γ ↔
      ∀ ρ : ToricRay γ, u.1 (primitiveGenerator hi (hσ.of_isFaceOf hγ) ρ) = 0 := by
  rw [mem_dualSemigroupPerp_iff]
  constructor
  · intro h ρ
    have hmem : i (primitiveGenerator hi (hσ.of_isFaceOf hγ) ρ) ∈ γ :=
      ρ.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hγ) ρ)
    have h0 := h _ hmem
    rw [hi.realCharacter_apply] at h0
    exact_mod_cast h0
  · intro h y hy
    have hγc : IsToricCone i γ := hσ.of_isFaceOf hγ
    have hhull : γ = PointedCone.hull ℝ (i '' Set.range (primitiveGenerator hi hγc)) :=
      (hγc.hull_primitiveGenerator hi).symm
    rw [hhull] at hy
    have hsub : PointedCone.hull ℝ (i '' Set.range (primitiveGenerator hi hγc)) ≤
        PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter u.1)) := by
      rw [PointedCone.hull, Submodule.span_le]
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      simp [LinearMap.mem_ker, hi.realCharacter_apply, h ρ]
    exact hsub hy

end TorusAndOrbits

end Papers.arxiv_2510_16638
