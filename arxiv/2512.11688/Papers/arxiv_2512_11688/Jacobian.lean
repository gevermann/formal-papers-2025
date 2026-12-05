module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruslan Nauryzbaev, Ivan Shestakov, Ualbai
   Umirbaev, "Chein Automorphisms of Free Metabelian Anticommutative Algebras",
   arXiv:2512.11688, https://arxiv.org/abs/2512.11688v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11688.Representations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Jacobian Matrices, Chain Rule, and the $\mathrm{IAut}(A)$ Embedding

Formalization of Section 3 of Ruslan Nauryzbaev, Ivan Shestakov, and Ualbai Umirbaev,
*"Chein Automorphisms of Free Metabelian Anticommutative Algebras"* (`arXiv:2512.11688v1`).

## Main declarations

- **Endomorphism parametrization & induced enveloping endomorphism**: `endOfTuple` (identifying
  an endomorphism $\phi = (f_1, \dots, f_n)$ of $A$ with its tuple of generator images) and
  `inducedEndU` (the induced unital $K$-algebra endomorphism $\tilde{\phi} : U \to U$ sending
  $z_i = R_{y_i}$ to $R_{\tilde{f}_i}$), with functoriality `inducedEndU_id` and
  `inducedEndU_comp`.
- **Jacobian matrix and chain rule**: `jacobian` ($J(\phi) = [\partial f_j /
  \partial x_i]_{1 \le i,j \le n} \in M_n(U)$), `chain_rule_foxDeriv`, `chain_rule_foxGrad`,
  `jacobian_id`, `jacobian_comp` ($J(\phi \circ \psi) = J(\phi) (J(\psi))^{\tilde{\phi}}$), and
  augmentation compatibility `augmentation_foxDeriv` / `jacobian_map_augmentation`.
- **Lemma 3**: `lemma3_end_is_aut_iff_isUnit_jacobian`, proving unconditionally
  that an endomorphism $\phi$ of $A$ is an automorphism if and only if $J(\phi)$ is invertible
  over $U$.
- **$\mathrm{IAut}(A)$, $SL_n(U)$, and Corollary 1**: `iaSubgroup`, `SLnU`,
  `jacobian_mem_iaut_form`, `jacobianMonoidHom`, and `corollary1_jacobian_iaut_embedding`
  proving that $J : \mathrm{IAut}(A) \to SL_n(U)$ is an injective group homomorphism.

## Axioms

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_11688

/-! ### 1. Endomorphism Tuple Parametrization and Induced Enveloping Endomorphism -/

section InducedEndomorphism

/-- The endomorphism $\phi = (f_1, \dots, f_n)$ of `MetabelianAnticommAlg K n` uniquely determined
by sending `gen K i` to `f i` for each `i : Fin n`. -/
@[expose] noncomputable def endOfTuple {K : Type*} {n : ℕ} [Field K]
    (f : Fin n → MetabelianAnticommAlg K n) :
    MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
  FreeMetabelianAnticommAlgebra.lift K
    (FreeMetabelianAnticommAlgebra.isAnticommutativeMul K (Fin n))
    (FreeMetabelianAnticommAlgebra.isMetabelianAlg K (Fin n)) f

/-- Definitional unfolding of `endOfTuple`. -/
theorem endOfTuple_def {K : Type*} {n : ℕ} [Field K]
    (f : Fin n → MetabelianAnticommAlg K n) :
    endOfTuple f =
      FreeMetabelianAnticommAlgebra.lift K
        (FreeMetabelianAnticommAlgebra.isAnticommutativeMul K (Fin n))
        (FreeMetabelianAnticommAlgebra.isMetabelianAlg K (Fin n)) f := rfl

@[simp, grind =]
theorem endOfTuple_gen {K : Type*} {n : ℕ} [Field K]
    (f : Fin n → MetabelianAnticommAlg K n) (i : Fin n) :
    endOfTuple f (gen K i) = f i :=
  FreeMetabelianAnticommAlgebra.lift_of_apply K
    (FreeMetabelianAnticommAlgebra.isAnticommutativeMul K (Fin n))
    (FreeMetabelianAnticommAlgebra.isMetabelianAlg K (Fin n)) f i

/-- Any endomorphism `φ` of `MetabelianAnticommAlg K n` agrees with `endOfTuple f` when
`φ (gen K i) = f i` for all `i : Fin n`. -/
theorem endOfTuple_of_eq {K : Type*} {n : ℕ} [Field K]
    {φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n}
    {f : Fin n → MetabelianAnticommAlg K n} (hf : ∀ i : Fin n, φ (gen K i) = f i) :
    φ = endOfTuple f :=
  FreeMetabelianAnticommAlgebra.hom_ext fun i ↦ (hf i).trans (endOfTuple_gen f i).symm

/-- Every endomorphism `φ` equals `endOfTuple (fun i ↦ φ (gen K i))`. -/
theorem endOfTuple_self {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    endOfTuple (fun i ↦ φ (gen K i)) = φ :=
  (endOfTuple_of_eq fun _ ↦ rfl).symm

@[simp, grind =]
theorem endOfTuple_gen_id (K : Type*) (n : ℕ) [Field K] :
    endOfTuple (gen K (n := n)) = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
  refine FreeMetabelianAnticommAlgebra.hom_ext fun i ↦ ?_
  exact endOfTuple_gen (gen K) i

/-- Composition of tuple endomorphisms corresponds to componentwise evaluation. -/
theorem endOfTuple_comp {K : Type*} {n : ℕ} [Field K]
    (f g : Fin n → MetabelianAnticommAlg K n) :
    (endOfTuple f).comp (endOfTuple g) = endOfTuple (fun i ↦ endOfTuple f (g i)) := by
  refine FreeMetabelianAnticommAlgebra.hom_ext fun i ↦ ?_
  change endOfTuple f (endOfTuple g (gen K i)) = endOfTuple (fun i ↦ endOfTuple f (g i)) (gen K i)
  rw [endOfTuple_gen, endOfTuple_gen]

private lemma sum_pi_single_smul_iota {K : Type*} {n : ℕ} [Field K] (i : Fin n) :
    (∑ j : Fin n, (Pi.single i (1 : K) : Fin n → K) j • FreeAlgebra.ι K j) =
      FreeAlgebra.ι K i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The induced unital `K`-algebra endomorphism $\tilde{\phi} : U \to U$ of the universal
enveloping algebra $U = K\langle z_1, \dots, z_n\rangle$, mapping $z_i = R_{y_i}$ to
$R_{\widetilde{\phi(x_i)}} = \sum_{j=1}^n (\rho(\phi(x_i)))_Y(j) z_j$. -/
@[expose] noncomputable def inducedEndU {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    EnvelopingAssocAlg K n →ₐ[K] EnvelopingAssocAlg K n :=
  FreeAlgebra.lift K
    (fun i : Fin n ↦ ∑ j : Fin n, (umirbaevRep K n (φ (gen K i))).y j • FreeAlgebra.ι K j)

/-- Definitional unfolding of `inducedEndU`. -/
theorem inducedEndU_def {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    inducedEndU φ =
      FreeAlgebra.lift K
        (fun i : Fin n ↦ ∑ j : Fin n, (umirbaevRep K n (φ (gen K i))).y j • FreeAlgebra.ι K j) :=
  rfl

@[simp, grind =]
theorem inducedEndU_ι {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) (i : Fin n) :
    inducedEndU φ (FreeAlgebra.ι K i) =
      ∑ j : Fin n, (umirbaevRep K n (φ (gen K i))).y j • FreeAlgebra.ι K j :=
  FreeAlgebra.lift_ι_apply _ i

private lemma metabelian_induction {K X : Type*} [Field K]
    {P : FreeMetabelianAnticommAlgebra K X → Prop}
    (h0 : P 0)
    (hof : ∀ x : X, P (FreeMetabelianAnticommAlgebra.of K x))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (c : K) a, P a → P (c • a))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (a : FreeMetabelianAnticommAlgebra K X) : P a := by
  obtain ⟨b, rfl⟩ := FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm_surjective K a
  obtain ⟨p, rfl⟩ := FreeAnticommAlgebra.mk_surjective K b
  refine MonoidAlgebra.induction_linear p
    (by simpa only [map_zero] using h0)
    (fun p₁ p₂ h₁ h₂ ↦ by simpa only [map_add] using hadd _ _ h₁ h₂)
    (fun w c ↦ ?_)
  have hsingle : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : K) := by
    simp [MonoidAlgebra.smul_single]
  rw [hsingle, map_smul, map_smul]
  clear hsingle
  refine hsmul c _ ?_
  change P (FreeMetabelianAnticommAlgebra.mkFromFreeAnticomm K (FreeAnticommAlgebra.word K w))
  induction w with
  | ih1 x => exact hof x
  | ih2 u v ihu ihv =>
    rw [FreeAnticommAlgebra.word_mul, map_mul]
    exact hmul _ _ ihu ihv

/-- Compatibility of `inducedEndU φ` with right-multiplication operators $R_{\tilde{a}}$ for
arbitrary $a \in A$: $\tilde{\phi}(R_{\tilde{a}}) = R_{\widetilde{\phi(a)}}$. -/
theorem inducedEndU_sum_y {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n)
    (a : MetabelianAnticommAlg K n) :
    inducedEndU φ (∑ j : Fin n, (umirbaevRep K n a).y j • FreeAlgebra.ι K j) =
      ∑ j : Fin n, (umirbaevRep K n (φ a)).y j • FreeAlgebra.ι K j := by
  refine metabelian_induction
    (P := fun x ↦ inducedEndU φ (∑ j : Fin n, (umirbaevRep K n x).y j • FreeAlgebra.ι K j) =
      ∑ j : Fin n, (umirbaevRep K n (φ x)).y j • FreeAlgebra.ι K j)
    (by simp) (fun k ↦ ?_)
    (fun x y ihx ihy ↦ by
      simp only [map_add, SemidirectYT.add_y, Pi.add_apply, add_smul, Finset.sum_add_distrib,
        ihx, ihy])
    (fun c x ihx ↦ by
      simp only [map_smul, SemidirectYT.smul_y, Pi.smul_apply, smul_eq_mul, mul_smul,
        ← Finset.smul_sum, ihx])
    (fun x y _ _ ↦ by simp [map_mul]) a
  change inducedEndU φ (∑ j : Fin n, (umirbaevRep K n (gen K k)).y j • FreeAlgebra.ι K j) =
    ∑ j : Fin n, (umirbaevRep K n (φ (gen K k))).y j • FreeAlgebra.ι K j
  rw [umirbaevRep_gen, sum_pi_single_smul_iota, inducedEndU_ι]

@[simp, grind =]
theorem inducedEndU_id (K : Type*) (n : ℕ) [Field K] :
    inducedEndU (NonUnitalAlgHom.id K (MetabelianAnticommAlg K n)) =
      AlgHom.id K (EnvelopingAssocAlg K n) := by
  apply FreeAlgebra.hom_ext
  funext i
  change inducedEndU (NonUnitalAlgHom.id K (MetabelianAnticommAlg K n)) (FreeAlgebra.ι K i) =
    FreeAlgebra.ι K i
  rw [inducedEndU_ι]
  change ∑ j : Fin n, (umirbaevRep K n (gen K i)).y j • FreeAlgebra.ι K j = FreeAlgebra.ι K i
  rw [umirbaevRep_gen]
  exact sum_pi_single_smul_iota (K := K) i

/-- Functoriality of $\phi \mapsto \tilde{\phi}$: $\widetilde{\phi \circ \psi} =
\tilde{\phi} \circ \tilde{\psi}$. -/
theorem inducedEndU_comp {K : Type*} {n : ℕ} [Field K]
    (φ ψ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    inducedEndU (φ.comp ψ) = (inducedEndU φ).comp (inducedEndU ψ) := by
  apply FreeAlgebra.hom_ext
  funext i
  change inducedEndU (φ.comp ψ) (FreeAlgebra.ι K i) =
    inducedEndU φ (inducedEndU ψ (FreeAlgebra.ι K i))
  rw [inducedEndU_ι, inducedEndU_ι, inducedEndU_sum_y (K := K) (n := n) φ (ψ (gen K i))]
  rfl

end InducedEndomorphism

/-! ### 2. Jacobian Matrix and Chain Rule -/

section JacobianAndChainRule

/-- The Jacobian matrix $J(\phi) = \left[\frac{\partial \phi(x_j)}{\partial x_i}
\right]_{1 \le i,j \le n} \in M_n(U)$ of an endomorphism $\phi$ of `MetabelianAnticommAlg K n`. -/
@[expose] noncomputable def jacobian {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n) :=
  Matrix.of fun i j ↦ foxDeriv (φ (gen K j)) i

/-- Definitional unfolding of `jacobian`. -/
theorem jacobian_def {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    jacobian φ = Matrix.of fun i j ↦ foxDeriv (φ (gen K j)) i := rfl

@[simp, grind =]
theorem jacobian_apply {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) (i j : Fin n) :
    jacobian φ i j = foxDeriv (φ (gen K j)) i := rfl

@[simp, grind =]
theorem jacobian_id (K : Type*) (n : ℕ) [Field K] :
    jacobian (NonUnitalAlgHom.id K (MetabelianAnticommAlg K n)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [jacobian_apply]
  change foxDeriv (gen K j) i = (1 : Matrix (Fin n) (Fin n) _) i j
  rw [foxDeriv_gen, Matrix.one_apply]

/-- **Chain rule** for Fox derivatives in `MetabelianAnticommAlg K n` (Section 3, p. 5):
$\frac{\partial \phi(g)}{\partial x_i} = \sum_{j=1}^n \frac{\partial \phi(x_j)}{\partial x_i}
\left(\frac{\partial g}{\partial x_j}\right)^{\tilde{\phi}}$. -/
theorem chain_rule_foxDeriv {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n)
    (g : MetabelianAnticommAlg K n) (i : Fin n) :
    foxDeriv (φ g) i =
      ∑ j : Fin n, foxDeriv (φ (gen K j)) i * inducedEndU φ (foxDeriv g j) := by
  let chainRep : MetabelianAnticommAlg K n →ₙₐ[K] SemidirectYT K n :=
    { toFun := fun x ↦
        ⟨(umirbaevRep K n (φ x)).y,
         fun r ↦ ∑ j : Fin n, foxDeriv (φ (gen K j)) r * inducedEndU φ (foxDeriv x j)⟩
      map_zero' := SemidirectYT.ext (by simp) (funext fun _ ↦ by simp)
      map_add' := fun a b ↦ SemidirectYT.ext (by simp) (funext fun _ ↦ by
        simp [mul_add, Finset.sum_add_distrib])
      map_smul' := fun c a ↦ SemidirectYT.ext (by simp) (funext fun _ ↦ by
        simp [Finset.smul_sum])
      map_mul' := fun a b ↦ by
        refine SemidirectYT.ext (by simp [map_mul]) (funext fun r ↦ ?_)
        simp only [SemidirectYT.mul_t]
        have hterm : ∀ j : Fin n,
            foxDeriv (φ (gen K j)) r * inducedEndU φ (foxDeriv (a * b) j) =
              (foxDeriv (φ (gen K j)) r * inducedEndU φ (foxDeriv a j)) *
                (∑ s : Fin n, (umirbaevRep K n (φ b)).y s • FreeAlgebra.ι K s) -
              (foxDeriv (φ (gen K j)) r * inducedEndU φ (foxDeriv b j)) *
                (∑ s : Fin n, (umirbaevRep K n (φ a)).y s • FreeAlgebra.ι K s) := by
          intro j
          rw [foxDeriv_mul, map_sub, map_mul, map_mul, inducedEndU_sum_y, inducedEndU_sum_y,
            mul_sub, mul_assoc, mul_assoc]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] }
  have heq : (umirbaevRep K n).comp φ = chainRep := by
    refine FreeMetabelianAnticommAlgebra.hom_ext fun k ↦ ?_
    refine SemidirectYT.ext rfl (funext fun r ↦ ?_)
    change (umirbaevRep K n (φ (gen K k))).t r =
      ∑ j : Fin n, foxDeriv (φ (gen K j)) r * inducedEndU φ (foxDeriv (gen K k) j)
    rw [Finset.sum_eq_single k]
    · simp [foxDeriv_def]
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  exact congrFun (congrArg SemidirectYT.t (DFunLike.congr_fun heq g)) i

/-- Matrix-vector form of the chain rule:
$\partial(\phi(g)) = J(\phi) (\partial(g))^{\tilde{\phi}}$. -/
theorem chain_rule_foxGrad {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n)
    (g : MetabelianAnticommAlg K n) :
    foxGrad (φ g) = Matrix.mulVec (jacobian φ) (inducedEndU φ ∘ foxGrad g) := by
  funext i
  rw [foxGrad_apply, chain_rule_foxDeriv, Matrix.mulVec, dotProduct]
  rfl

/-- **Equation (`\ref{f10}`)**: Jacobian chain rule for endomorphism composition,
$J(\phi \circ \psi) = J(\phi) (J(\psi))^{\tilde{\phi}}$. -/
theorem jacobian_comp {K : Type*} {n : ℕ} [Field K]
    (φ ψ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    jacobian (φ.comp ψ) = jacobian φ * (jacobian ψ).map (inducedEndU φ) := by
  refine Matrix.ext fun i k ↦ ?_
  rw [jacobian_apply, NonUnitalAlgHom.comp_apply, chain_rule_foxDeriv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacobian_apply, Matrix.map_apply, jacobian_apply]

/-- Augmentation compatibility of Fox derivatives: the constant term of
$\frac{\partial a}{\partial x_i}$ equals the $i$-th $Y$-coordinate of $\rho(a)$. -/
theorem augmentation_foxDeriv {K : Type*} {n : ℕ} [Field K]
    (a : MetabelianAnticommAlg K n) (i : Fin n) :
    FreeAlgebra.augmentation K (Fin n) (foxDeriv a i) = (umirbaevRep K n a).y i := by
  let augHom : MetabelianAnticommAlg K n →ₙₐ[K] SemidirectYT K n :=
    { toFun := fun x ↦ ⟨fun r ↦ FreeAlgebra.augmentation K (Fin n) (foxDeriv x r), 0⟩
      map_zero' := SemidirectYT.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      map_add' := fun x y ↦ SemidirectYT.ext
        (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      map_smul' := fun c x ↦ SemidirectYT.ext
        (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      map_mul' := fun x y ↦ SemidirectYT.ext
        (funext fun r ↦ by simp [foxDeriv_mul])
        (funext fun _ ↦ by simp) }
  let yHom : MetabelianAnticommAlg K n →ₙₐ[K] SemidirectYT K n :=
    { toFun := fun x ↦ ⟨(umirbaevRep K n x).y, 0⟩
      map_zero' := SemidirectYT.ext (by simp) (funext fun _ ↦ by simp)
      map_add' := fun x y ↦ SemidirectYT.ext (by simp) (funext fun _ ↦ by simp)
      map_smul' := fun c x ↦ SemidirectYT.ext (by simp) (funext fun _ ↦ by simp)
      map_mul' := fun x y ↦ SemidirectYT.ext (by simp [map_mul])
        (funext fun _ ↦ by simp) }
  have heq : augHom = yHom := by
    refine FreeMetabelianAnticommAlgebra.hom_ext fun k ↦ ?_
    refine SemidirectYT.ext (funext fun r ↦ ?_) rfl
    change FreeAlgebra.augmentation K (Fin n) (foxDeriv (gen K k) r) =
      (umirbaevRep K n (gen K k)).y r
    rw [foxDeriv_gen, umirbaevRep_gen]
    dsimp only
    rw [Pi.single_apply]
    split_ifs <;> simp
  exact congrFun (congrArg SemidirectYT.y (DFunLike.congr_fun heq a)) i

/-- Entrywise augmentation of $J(\phi)$ recovers the matrix of $\phi$ induced on $Y = A / A^2$. -/
theorem jacobian_map_augmentation {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) (i j : Fin n) :
    (jacobian φ).map (FreeAlgebra.augmentation K (Fin n)) i j =
      (umirbaevRep K n (φ (gen K j))).y i := by
  rw [Matrix.map_apply, jacobian_apply, augmentation_foxDeriv]

/-- An endomorphism $\phi$ induces the identity on $Y = A / A^2$ (i.e. $\phi(x_j) - x_j \in A^2$
for all $j$) if and only if the augmented Jacobian matrix $J(\phi)^{\varepsilon}$ is $I_n$. -/
theorem jacobian_map_augmentation_eq_one_iff {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    (jacobian φ).map (FreeAlgebra.augmentation K (Fin n)) = 1 ↔
      ∀ j : Fin n, φ (gen K j) - gen K j ∈ commutatorIdeal K n := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_commutatorIdeal_iff_y_eq_zero]
    funext i
    have hij := congrFun (congrFun h i) j
    rw [jacobian_map_augmentation, Matrix.one_apply] at hij
    simp only [map_sub, SemidirectYT.sub_y, Pi.sub_apply, Pi.zero_apply, umirbaevRep_gen,
      Pi.single_apply, hij, sub_self]
  · refine Matrix.ext fun i j ↦ ?_
    rw [jacobian_map_augmentation, Matrix.one_apply]
    have hj := (mem_commutatorIdeal_iff_y_eq_zero _).mp (h j)
    have hji := congrFun hj i
    simp only [map_sub, SemidirectYT.sub_y, Pi.sub_apply, Pi.zero_apply, umirbaevRep_gen,
      Pi.single_apply, sub_eq_zero] at hji
    exact hji

/-- Uniqueness from Jacobian: if $J(\phi) = I_n$, then $\phi = \mathrm{id}_A$. -/
theorem end_eq_id_of_jacobian_eq_one {K : Type*} {n : ℕ} [Field K]
    {φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n}
    (hφ : jacobian φ = 1) :
    φ = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
  refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
  apply lemma1_umirbaevRep_injective K n
  refine SemidirectYT.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change (umirbaevRep K n (φ (gen K j))).y i = (umirbaevRep K n (gen K j)).y i
    rw [← jacobian_map_augmentation, hφ, Matrix.map_apply, Matrix.one_apply, umirbaevRep_gen]
    dsimp only
    rw [Pi.single_apply]
    split_ifs <;> simp
  · change foxDeriv (φ (gen K j)) i = (umirbaevRep K n (gen K j)).t i
    rw [← jacobian_apply, hφ, Matrix.one_apply]
    simp [umirbaevRep_gen, Pi.single_apply]

end JacobianAndChainRule

/-! ### 3. Lemma 3: Jacobian Criterion for Automorphisms -/

section Lemma3

private lemma matrix_map_mul {m k l R S F : Type*} [Fintype k] [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (A : Matrix m k R) (B : Matrix k l R) :
    (A * B).map f = A.map f * B.map f := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_one {m R S F : Type*} [DecidableEq m] [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) :
    (1 : Matrix m m R).map f = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.one_apply, apply_ite f, map_one, map_zero]

private lemma matrix_map_map {m k R S T : Type*} (f : R → S) (g : S → T) (A : Matrix m k R) :
    (A.map f).map g = A.map (g ∘ f) := by
  refine Matrix.ext fun _ _ ↦ rfl

private lemma matrix_map_algHom_id {m k R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (M : Matrix m k A) :
    M.map (AlgHom.id R A) = M := by
  refine Matrix.ext fun _ _ ↦ rfl

private lemma augmentation_comp_inducedEndU {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    (FreeAlgebra.augmentation K (Fin n)).comp (inducedEndU φ) =
      FreeAlgebra.augmentation K (Fin n) := by
  apply FreeAlgebra.hom_ext
  funext i
  change FreeAlgebra.augmentation K (Fin n) (inducedEndU φ (FreeAlgebra.ι K i)) =
    FreeAlgebra.augmentation K (Fin n) (FreeAlgebra.ι K i)
  simp [inducedEndU_ι]

private lemma inducedEndU_eq_id_of_sub_mem {K : Type*} {n : ℕ} [Field K]
    {φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n}
    (hφ : ∀ j : Fin n, φ (gen K j) - gen K j ∈ commutatorIdeal K n) :
    inducedEndU φ = AlgHom.id K (EnvelopingAssocAlg K n) := by
  apply FreeAlgebra.hom_ext
  funext i
  change inducedEndU φ (FreeAlgebra.ι K i) = FreeAlgebra.ι K i
  have hi := (mem_commutatorIdeal_iff_y_eq_zero _).mp (hφ i)
  have hy : (umirbaevRep K n (φ (gen K i))).y = Pi.single i 1 := by
    funext r
    have hr := congrFun hi r
    simp only [map_sub, SemidirectYT.sub_y, Pi.sub_apply, Pi.zero_apply, umirbaevRep_gen,
      sub_eq_zero] at hr
    exact hr
  rw [inducedEndU_ι, hy, sum_pi_single_smul_iota]

private lemma end_mem_commutatorIdeal {K : Type*} {n : ℕ} [Field K]
    (θ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n)
    {x : MetabelianAnticommAlg K n} (hx : x ∈ commutatorIdeal K n) :
    θ x ∈ commutatorIdeal K n := by
  have hsub : (commutatorIdeal K n).toSubmodule =
      NonAssocAlg.mulSubmodule K (⊤ : Submodule K (MetabelianAnticommAlg K n)) ⊤ :=
    NonAssocAlg.powSubmodule_two K (MetabelianAnticommAlg K n)
  have hx' : x ∈ NonAssocAlg.mulSubmodule K
      (⊤ : Submodule K (MetabelianAnticommAlg K n)) ⊤ := by
    rw [← hsub]; exact hx
  refine Submodule.span_induction (p := fun z _ ↦ θ z ∈ commutatorIdeal K n)
    ?_ (by simp)
    (fun _ _ _ _ hz hw ↦ by rw [map_add]; exact add_mem hz hw)
    (fun r _ _ hz ↦ by rw [map_smul]; exact SMulMemClass.smul_mem r hz) hx'
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [map_mul]
  exact mul_mem_commutatorIdeal (θ a) (θ b)

/-- **Lemma 3**: an endomorphism $\phi$ of $A = K_{\mathfrak{M}}\langle x_1,
\dots, x_n \rangle$ is an automorphism if and only if its Jacobian matrix $J(\phi) \in M_n(U)$
is invertible. -/
theorem lemma3_end_is_aut_iff_isUnit_jacobian {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n) :
    (∃ ψ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n,
      ψ.toNonUnitalAlgHom = φ) ↔ IsUnit (jacobian φ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, rfl⟩
    let φ₁ := ψ.toNonUnitalAlgHom
    let φ₂ := ψ.symm.toNonUnitalAlgHom
    have h12 : φ₁.comp φ₂ = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) :=
      FreeMetabelianAnticommAlgebra.hom_ext fun i ↦ ψ.apply_symm_apply (gen K i)
    have h21 : φ₂.comp φ₁ = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) :=
      FreeMetabelianAnticommAlgebra.hom_ext fun i ↦ ψ.symm_apply_apply (gen K i)
    have hright : jacobian φ₁ * (jacobian φ₂).map (inducedEndU φ₁) = 1 := by
      rw [← jacobian_comp, h12, jacobian_id]
    have hleft_raw : jacobian φ₂ * (jacobian φ₁).map (inducedEndU φ₂) = 1 := by
      rw [← jacobian_comp, h21, jacobian_id]
    have hleft : (jacobian φ₂).map (inducedEndU φ₁) * jacobian φ₁ = 1 := by
      have hm := congrArg (fun X ↦ X.map (inducedEndU φ₁)) hleft_raw
      rw [matrix_map_mul, matrix_map_one, matrix_map_map] at hm
      have hcomp : ((inducedEndU φ₁ : EnvelopingAssocAlg K n → EnvelopingAssocAlg K n) ∘
          (inducedEndU φ₂ : EnvelopingAssocAlg K n → EnvelopingAssocAlg K n)) = id := by
        funext u
        change ((inducedEndU φ₁).comp (inducedEndU φ₂)) u = u
        rw [← inducedEndU_comp, h12, inducedEndU_id, AlgHom.id_apply]
      rw [hcomp, Matrix.map_id] at hm
      exact hm
    exact ⟨⟨jacobian φ₁, (jacobian φ₂).map (inducedEndU φ₁), hright, hleft⟩, rfl⟩
  · rintro ⟨⟨_, M, hφM, hMφ⟩, rfl⟩
    let ε := FreeAlgebra.augmentation K (Fin n)
    let M₀ : Matrix (Fin n) (Fin n) K := (jacobian φ).map ε
    let N₀ : Matrix (Fin n) (Fin n) K := M.map ε
    have hM₀N₀ : M₀ * N₀ = 1 := by
      have hm := congrArg (fun X ↦ X.map ε) hφM
      rw [matrix_map_mul, matrix_map_one] at hm
      exact hm
    have hN₀M₀ : N₀ * M₀ = 1 := by
      have hm := congrArg (fun X ↦ X.map ε) hMφ
      rw [matrix_map_mul, matrix_map_one] at hm
      exact hm
    let α : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
      endOfTuple (fun j ↦ ∑ i : Fin n, N₀ i j • gen K i)
    let α' : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
      endOfTuple (fun j ↦ ∑ i : Fin n, M₀ i j • gen K i)
    have hα_comp : α.comp α' = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
      refine FreeMetabelianAnticommAlgebra.hom_ext fun k ↦ ?_
      change α (α' (gen K k)) = gen K k
      simp only [α, α', endOfTuple_gen, map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ i : Fin n,
          (∑ j : Fin n, M₀ j k • (N₀ i j • gen K i)) =
            (1 : Matrix (Fin n) (Fin n) K) i k • gen K i := by
        intro i
        have hsmul : ∀ j : Fin n,
            M₀ j k • (N₀ i j • gen K i) = (N₀ i j * M₀ j k) • gen K i := by
          intro j
          rw [smul_smul, mul_comm]
        simp_rw [hsmul, ← Finset.sum_smul]
        have hent : (∑ j : Fin n, N₀ i j * M₀ j k) = (N₀ * M₀) i k := rfl
        rw [hent, hN₀M₀]
      simp_rw [hcol, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hα'_comp : α'.comp α = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
      refine FreeMetabelianAnticommAlgebra.hom_ext fun k ↦ ?_
      change α' (α (gen K k)) = gen K k
      simp only [α, α', endOfTuple_gen, map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ i : Fin n,
          (∑ j : Fin n, N₀ j k • (M₀ i j • gen K i)) =
            (1 : Matrix (Fin n) (Fin n) K) i k • gen K i := by
        intro i
        have hsmul : ∀ j : Fin n,
            N₀ j k • (M₀ i j • gen K i) = (M₀ i j * N₀ j k) • gen K i := by
          intro j
          rw [smul_smul, mul_comm]
        simp_rw [hsmul, ← Finset.sum_smul]
        have hent : (∑ j : Fin n, M₀ i j * N₀ j k) = (M₀ * N₀) i k := rfl
        rw [hent, hM₀N₀]
      simp_rw [hcol, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hjac_α : jacobian α = N₀.map (algebraMap K (EnvelopingAssocAlg K n)) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [jacobian_apply, Matrix.map_apply]
      simp only [α, endOfTuple_gen, foxDeriv_sum, foxDeriv_smul, foxDeriv_gen,
        smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Algebra.algebraMap_eq_smul_one]
    let φ₁ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n := α.comp φ
    let M₁ : Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n) :=
      M.map (inducedEndU α) * M₀.map (algebraMap K (EnvelopingAssocAlg K n))
    have hφ₁_M₁ : jacobian φ₁ * M₁ = 1 := by
      have h1 : (jacobian φ).map (inducedEndU α) * M.map (inducedEndU α) = 1 := by
        rw [← matrix_map_mul, hφM, matrix_map_one]
      have h2 : N₀.map (algebraMap K (EnvelopingAssocAlg K n)) *
          M₀.map (algebraMap K (EnvelopingAssocAlg K n)) = 1 := by
        rw [← matrix_map_mul, hN₀M₀, matrix_map_one]
      calc jacobian φ₁ * M₁
          = (jacobian α * (jacobian φ).map (inducedEndU α)) *
              (M.map (inducedEndU α) * M₀.map (algebraMap K (EnvelopingAssocAlg K n))) := by
            rw [jacobian_comp]
        _ = jacobian α * (((jacobian φ).map (inducedEndU α) * M.map (inducedEndU α)) *
              M₀.map (algebraMap K (EnvelopingAssocAlg K n))) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.one_mul, hjac_α, h2]
    have hM₁_φ₁ : M₁ * jacobian φ₁ = 1 := by
      have h1 : M.map (inducedEndU α) * (jacobian φ).map (inducedEndU α) = 1 := by
        rw [← matrix_map_mul, hMφ, matrix_map_one]
      have h2 : M₀.map (algebraMap K (EnvelopingAssocAlg K n)) *
          N₀.map (algebraMap K (EnvelopingAssocAlg K n)) = 1 := by
        rw [← matrix_map_mul, hM₀N₀, matrix_map_one]
      calc M₁ * jacobian φ₁
          = (M.map (inducedEndU α) * M₀.map (algebraMap K (EnvelopingAssocAlg K n))) *
              (jacobian α * (jacobian φ).map (inducedEndU α)) := by
            rw [jacobian_comp]
        _ = M.map (inducedEndU α) * ((M₀.map (algebraMap K (EnvelopingAssocAlg K n)) *
              jacobian α) * (jacobian φ).map (inducedEndU α)) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hjac_α, h2, Matrix.one_mul, h1]
    have haug_φ₁ : (jacobian φ₁).map ε = 1 := by
      rw [jacobian_comp, matrix_map_mul, hjac_α, matrix_map_map]
      have hcomp1 : (ε ∘ algebraMap K (EnvelopingAssocAlg K n)) = id := by
        funext c
        exact ε.commutes c
      have hcomp2 : ((ε : EnvelopingAssocAlg K n → K) ∘
          (inducedEndU α : EnvelopingAssocAlg K n → EnvelopingAssocAlg K n)) = ε := by
        funext u
        exact DFunLike.congr_fun (augmentation_comp_inducedEndU α) u
      rw [hcomp1, Matrix.map_id, matrix_map_map, hcomp2]
      exact hN₀M₀
    have hφ₁_sub : ∀ j : Fin n, φ₁ (gen K j) - gen K j ∈ commutatorIdeal K n :=
      (jacobian_map_augmentation_eq_one_iff φ₁).mp haug_φ₁
    let R : Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n) :=
      Matrix.of fun i j ↦ foxDeriv (φ₁ (gen K j) - gen K j) i
    have hjac_φ₁_eq : jacobian φ₁ = 1 + R := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.add_apply, Matrix.one_apply, jacobian_apply]
      change foxDeriv (φ₁ (gen K j)) i =
        (if i = j then 1 else 0) + foxDeriv (φ₁ (gen K j) - gen K j) i
      rw [foxDeriv_sub, foxDeriv_gen]
      abel
    let S : Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n) := M₁ - 1
    have hM₁_eq : M₁ = 1 + S := by
      simp [S]
    have hS_eq : S = -R - R * S := by
      have hprod : (1 + R) * (1 + S) = 1 := by
        rw [← hjac_φ₁_eq, ← hM₁_eq]
        exact hφ₁_M₁
      rw [one_add_mul, mul_add, mul_one] at hprod
      calc S = 1 + S + (R + R * S) - 1 - R - R * S := by abel
        _ = 1 - 1 - R - R * S := by rw [hprod]
        _ = -R - R * S := by abel
    have hw_col : ∀ j : Fin n, ∃ w : Fin n → Fin n → EnvelopingAssocAlg K n,
        (∀ r i, w i r = -w r i) ∧ (∀ i, w i i = 0) ∧
        ∀ i, R i j = ∑ r : Fin n, FreeAlgebra.ι K r * w r i := fun j ↦
      lemma2_only_if (hφ₁_sub j)
    choose w hw_skew hw_diag hw_eq using hw_col
    have hS_col : ∀ j : Fin n, ∃ h ∈ commutatorIdeal K n, foxGrad h = fun i ↦ S i j := by
      intro j
      refine lemma2_if (fun i ↦ S i j)
        ⟨fun r i ↦ -w j r i - ∑ k : Fin n, w k r i * S k j, ?_, ?_, ?_⟩
      · intro r i
        dsimp only
        have hjri : w j i r = -w j r i := hw_skew j r i
        rw [hjri]
        have hterm : ∀ k : Fin n, w k i r * S k j = -(w k r i * S k j) := fun k ↦ by
          rw [hw_skew k r i, neg_mul]
        simp_rw [hterm, Finset.sum_neg_distrib]
        abel
      · intro i
        dsimp only
        simp [hw_diag]
      · intro i
        dsimp only
        have hSij := congrFun (congrFun hS_eq i) j
        rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, hw_eq j i] at hSij
        simp_rw [fun k ↦ hw_eq k i] at hSij
        calc S i j
            = -(∑ r : Fin n, FreeAlgebra.ι K r * w j r i) -
                ∑ k : Fin n, (∑ r : Fin n, FreeAlgebra.ι K r * w k r i) * S k j := hSij
          _ = -(∑ r : Fin n, FreeAlgebra.ι K r * w j r i) -
                ∑ r : Fin n, FreeAlgebra.ι K r * (∑ k : Fin n, w k r i * S k j) := by
              congr 1
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
          _ = ∑ r : Fin n, FreeAlgebra.ι K r * (-w j r i - ∑ k : Fin n, w k r i * S k j) := by
              simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    choose h hh_mem hh_grad using hS_col
    let χ : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
      endOfTuple (fun j ↦ gen K j + h j)
    have hjac_χ : jacobian χ = M₁ := by
      rw [hM₁_eq]
      refine Matrix.ext fun i j ↦ ?_
      rw [jacobian_apply, Matrix.add_apply, Matrix.one_apply]
      simp only [χ, endOfTuple_gen, foxDeriv_add, foxDeriv_gen]
      have hij : foxDeriv (h j) i = S i j := by
        rw [← foxGrad_apply, hh_grad j]
      rw [hij]
    have h_induced_φ₁ : inducedEndU φ₁ = AlgHom.id K (EnvelopingAssocAlg K n) :=
      inducedEndU_eq_id_of_sub_mem hφ₁_sub
    have h_induced_χ : inducedEndU χ = AlgHom.id K (EnvelopingAssocAlg K n) :=
      inducedEndU_eq_id_of_sub_mem fun j ↦ by simpa [χ] using hh_mem j
    have hφ₁_χ : φ₁.comp χ = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
      refine end_eq_id_of_jacobian_eq_one ?_
      rw [jacobian_comp, h_induced_φ₁, matrix_map_algHom_id, hjac_χ, hφ₁_M₁]
    have hχ_φ₁ : χ.comp φ₁ = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
      refine end_eq_id_of_jacobian_eq_one ?_
      rw [jacobian_comp, h_induced_χ, matrix_map_algHom_id, hjac_χ, hM₁_φ₁]
    let φ_inv : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n := χ.comp α
    have hleft_inv : ∀ x : MetabelianAnticommAlg K n, φ_inv (φ x) = x := by
      intro x
      change (χ.comp φ₁) x = x
      rw [hχ_φ₁]
      rfl
    have hright_inv : ∀ x : MetabelianAnticommAlg K n, φ (φ_inv x) = x := by
      intro x
      have hφ_eq : φ = α'.comp φ₁ := by
        calc φ = (NonUnitalAlgHom.id K (MetabelianAnticommAlg K n)).comp φ := rfl
          _ = (α'.comp α).comp φ := by rw [hα'_comp]
          _ = α'.comp φ₁ := rfl
      calc φ (φ_inv x) = (α'.comp ((φ₁.comp χ).comp α)) x := by
            conv_lhs => rw [hφ_eq]
            rfl
        _ = (α'.comp α) x := by rw [hφ₁_χ]; rfl
        _ = x := by rw [hα'_comp]; rfl
    refine ⟨
      { φ with
        invFun := φ_inv
        left_inv := hleft_inv
        right_inv := hright_inv }, rfl⟩

end Lemma3

/-! ### 4. $\mathrm{IAut}(A)$, $SL_n(U)$, and Corollary 1 -/

section IAAndCorollary1

/-- Scoped group structure on $\mathrm{Aut}(A)$ with composition $(\phi \cdot \psi)(a) =
\phi(\psi(a))$. -/
noncomputable scoped instance instGroupMetabelianAnticommAlgEquiv
    {K : Type*} {n : ℕ} [Field K] :
    Group (MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) where
  mul φ ψ := ψ.trans φ
  mul_assoc _ _ _ := NonUnitalAlgEquiv.ext fun _ ↦ rfl
  one := NonUnitalAlgEquiv.refl K (MetabelianAnticommAlg K n)
  one_mul _ := NonUnitalAlgEquiv.ext fun _ ↦ rfl
  mul_one _ := NonUnitalAlgEquiv.ext fun _ ↦ rfl
  inv φ := φ.symm
  inv_mul_cancel φ := NonUnitalAlgEquiv.ext fun x ↦ φ.symm_apply_apply x

/-- The subgroup $\mathrm{IAut}(A)$ of `IA`-automorphisms of `MetabelianAnticommAlg K n`,
consisting of automorphisms inducing the identity on $Y = A / A^2$ (equivalently
$\phi(x_i) - x_i \in A^2$ for all $i$). -/
def iaSubgroup (K : Type*) (n : ℕ) [Field K] :
    Subgroup (MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) where
  carrier := {φ | ∀ i : Fin n, φ (gen K i) - gen K i ∈ commutatorIdeal K n}
  mul_mem' {φ ψ} hφ hψ i := by
    have h2 : φ (ψ (gen K i) - gen K i) ∈ commutatorIdeal K n :=
      end_mem_commutatorIdeal φ.toNonUnitalAlgHom (hψ i)
    have heq : (φ * ψ) (gen K i) - gen K i =
        φ (ψ (gen K i) - gen K i) + (φ (gen K i) - gen K i) := by
      change φ (ψ (gen K i)) - gen K i = _
      rw [map_sub]
      abel
    rw [heq]
    exact add_mem h2 (hφ i)
  one_mem' i := by
    change gen K i - gen K i ∈ commutatorIdeal K n
    rw [sub_self]
    exact zero_mem _
  inv_mem' {φ} hφ i := by
    have h2 : φ⁻¹ (φ (gen K i) - gen K i) ∈ commutatorIdeal K n :=
      end_mem_commutatorIdeal φ⁻¹.toNonUnitalAlgHom (hφ i)
    have heq : φ⁻¹ (gen K i) - gen K i = -(φ⁻¹ (φ (gen K i) - gen K i)) := by
      change φ.symm (gen K i) - gen K i = -(φ.symm (φ (gen K i) - gen K i))
      rw [map_sub, φ.symm_apply_apply]
      abel
    rw [heq]
    exact neg_mem h2

@[simp, grind =]
theorem mem_iaSubgroup_iff {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    φ ∈ iaSubgroup K n ↔ ∀ i : Fin n, φ (gen K i) - gen K i ∈ commutatorIdeal K n := Iff.rfl

/-- Characterization of `φ ∈ iaSubgroup K n` via the $Y$-coordinates of `umirbaevRep`. -/
theorem mem_iaSubgroup_iff_y_eq {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    φ ∈ iaSubgroup K n ↔ ∀ i : Fin n, (umirbaevRep K n (φ (gen K i))).y = Pi.single i 1 := by
  simp only [mem_iaSubgroup_iff, mem_commutatorIdeal_iff_y_eq_zero, map_sub, SemidirectYT.sub_y,
    umirbaevRep_gen, sub_eq_zero]

/-- For every $\phi \in \mathrm{IAut}(A)$, the induced endomorphism $\tilde{\phi}$ of $U$ is the
identity. -/
theorem inducedEndU_eq_id_of_mem_iaSubgroup {K : Type*} {n : ℕ} [Field K]
    {φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n}
    (hφ : φ ∈ iaSubgroup K n) :
    inducedEndU φ.toNonUnitalAlgHom = AlgHom.id K (EnvelopingAssocAlg K n) :=
  inducedEndU_eq_id_of_sub_mem hφ

/-- On $\mathrm{IAut}(A)$, the Jacobian matrix is strictly multiplicative:
$J(\phi \circ \psi) = J(\phi) J(\psi)$. -/
theorem jacobian_mul_of_mem_iaSubgroup {K : Type*} {n : ℕ} [Field K]
    {φ ψ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n}
    (hφ : φ ∈ iaSubgroup K n) (_hψ : ψ ∈ iaSubgroup K n) :
    jacobian ((φ * ψ).toNonUnitalAlgHom) =
      jacobian φ.toNonUnitalAlgHom * jacobian ψ.toNonUnitalAlgHom := by
  have hcomp : (φ * ψ).toNonUnitalAlgHom = φ.toNonUnitalAlgHom.comp ψ.toNonUnitalAlgHom := rfl
  rw [hcomp, jacobian_comp, inducedEndU_eq_id_of_mem_iaSubgroup hφ, matrix_map_algHom_id]

/-- For every $\phi \in \mathrm{IAut}(A)$, $J(\phi) = I_n + R$ where each column of $R$ satisfies
Lemma 2's skew-symmetric factorization condition (`eq. (f8)`). -/
theorem jacobian_mem_iaut_form {K : Type*} {n : ℕ} [Field K]
    {φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n}
    (hφ : φ ∈ iaSubgroup K n) :
    ∃ R : Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n),
      jacobian φ.toNonUnitalAlgHom = 1 + R ∧
      ∀ j : Fin n, ∃ w : Fin n → Fin n → EnvelopingAssocAlg K n,
        (∀ r i, w i r = -w r i) ∧
        (∀ i, w i i = 0) ∧
        ∀ i, R i j = ∑ r : Fin n, FreeAlgebra.ι K r * w r i := by
  refine ⟨Matrix.of fun i j ↦ foxDeriv (φ (gen K j) - gen K j) i, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.add_apply, Matrix.one_apply, jacobian_apply]
    change foxDeriv (φ (gen K j)) i =
      (if i = j then 1 else 0) + foxDeriv (φ (gen K j) - gen K j) i
    rw [foxDeriv_sub, foxDeriv_gen]
    abel
  · intro j
    exact lemma2_only_if (hφ j)

/-- The special linear group $SL_n(U)$ over $U = K\langle z_1, \dots, z_n\rangle$, consisting of
invertible $n \times n$ matrices $M \in GL_n(U)$ whose constant part (under the augmentation
$\varepsilon : U \to K$) has determinant $1$. -/
def SLnU (K : Type*) (n : ℕ) [Field K] :
    Subgroup (Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n))ˣ where
  carrier := {M | (M.val.map (FreeAlgebra.augmentation K (Fin n))).det = 1}
  mul_mem' {M N} hM hN := by
    change ((M.val * N.val).map (FreeAlgebra.augmentation K (Fin n))).det = 1
    change (M.val.map (FreeAlgebra.augmentation K (Fin n))).det = 1 at hM
    change (N.val.map (FreeAlgebra.augmentation K (Fin n))).det = 1 at hN
    rw [matrix_map_mul, Matrix.det_mul, hM, hN, mul_one]
  one_mem' := by
    change ((1 : Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n)).map
      (FreeAlgebra.augmentation K (Fin n))).det = 1
    rw [matrix_map_one, Matrix.det_one]
  inv_mem' {M} hM := by
    change (M⁻¹.val.map (FreeAlgebra.augmentation K (Fin n))).det = 1
    change (M.val.map (FreeAlgebra.augmentation K (Fin n))).det = 1 at hM
    have hinv : M.val * M⁻¹.val = 1 := M.mul_inv
    have hdet := congrArg (fun X ↦ (X.map (FreeAlgebra.augmentation K (Fin n))).det) hinv
    rw [matrix_map_mul, matrix_map_one, Matrix.det_mul, Matrix.det_one, hM, one_mul] at hdet
    exact hdet

@[simp, grind =]
theorem mem_SLnU_iff {K : Type*} {n : ℕ} [Field K]
    (M : (Matrix (Fin n) (Fin n) (EnvelopingAssocAlg K n))ˣ) :
    M ∈ SLnU K n ↔ (M.val.map (FreeAlgebra.augmentation K (Fin n))).det = 1 := Iff.rfl

/-- The group homomorphism $J : \mathrm{IAut}(A) \to SL_n(U)$ sending an `IA`-automorphism
$\phi$ to its Jacobian matrix $J(\phi)$ (**Corollary 1**). -/
@[expose] noncomputable def jacobianMonoidHom {K : Type*} {n : ℕ} [Field K] :
    iaSubgroup K n →* SLnU K n where
  toFun φ :=
    ⟨{ val := jacobian φ.1.toNonUnitalAlgHom
       inv := jacobian (φ⁻¹).1.toNonUnitalAlgHom
       val_inv := by
         rw [← jacobian_mul_of_mem_iaSubgroup φ.2 φ⁻¹.2, ← Subgroup.coe_mul, mul_inv_cancel,
           Subgroup.coe_one]
         exact jacobian_id K n
       inv_val := by
         rw [← jacobian_mul_of_mem_iaSubgroup φ⁻¹.2 φ.2, ← Subgroup.coe_mul, inv_mul_cancel,
           Subgroup.coe_one]
         exact jacobian_id K n },
     by
       rw [mem_SLnU_iff]
       change ((jacobian φ.1.toNonUnitalAlgHom).map (FreeAlgebra.augmentation K (Fin n))).det = 1
       rw [(jacobian_map_augmentation_eq_one_iff φ.1.toNonUnitalAlgHom).mpr φ.2, Matrix.det_one]⟩
  map_one' := by
    refine Subtype.ext (Units.ext ?_)
    exact jacobian_id K n
  map_mul' φ ψ := by
    refine Subtype.ext (Units.ext ?_)
    exact jacobian_mul_of_mem_iaSubgroup φ.2 ψ.2

@[simp, grind =]
theorem jacobianMonoidHom_apply_val {K : Type*} {n : ℕ} [Field K]
    (φ : iaSubgroup K n) :
    (jacobianMonoidHom φ).1.val = jacobian φ.1.toNonUnitalAlgHom := rfl

/-- **Corollary 1**: the Jacobian homomorphism $J : \mathrm{IAut}(A) \to SL_n(U)$
is an injective group homomorphism (group embedding). -/
theorem corollary1_jacobian_iaut_embedding {K : Type*} {n : ℕ} [Field K] :
    Function.Injective (jacobianMonoidHom (K := K) (n := n)) := by
  rw [injective_iff_map_eq_one]
  intro φ hφ
  have hjac : jacobian φ.1.toNonUnitalAlgHom = 1 :=
    congrArg (fun x : SLnU K n ↦ x.1.val) hφ
  have hid : φ.1.toNonUnitalAlgHom = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) :=
    end_eq_id_of_jacobian_eq_one hjac
  refine Subtype.ext (NonUnitalAlgEquiv.ext fun x ↦ ?_)
  exact DFunLike.congr_fun hid x

/-- Characterization of $\mathrm{IAut}(A)$ as the kernel of the canonical descent homomorphism
$\mathrm{Aut}(A) \to \mathrm{Aut}(A / A^2)$: an automorphism $\phi$ lies in `iaSubgroup K n` if
and only if `NonAssocAlg.modPowAut 2 φ` is the identity automorphism of $A / A^2$. -/
theorem mem_iaSubgroup_iff_modPowAut_eq_refl {K : Type*} {n : ℕ} [Field K]
    (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n) :
    φ ∈ iaSubgroup K n ↔ NonAssocAlg.modPowAut 2 φ = NonUnitalAlgEquiv.refl K _ := by
  refine ⟨fun hφ ↦ ?_, fun h i ↦ ?_⟩
  · have hsub : ∀ a : MetabelianAnticommAlg K n, φ a - a ∈ commutatorIdeal K n := by
      refine metabelian_induction
        (P := fun a ↦ φ a - a ∈ commutatorIdeal K n)
        (by simp)
        (fun i ↦ hφ i)
        (fun a b ha hb ↦ by
          have heq : φ (a + b) - (a + b) = (φ a - a) + (φ b - b) := by
            rw [map_add]
            abel
          rw [heq]
          exact add_mem ha hb)
        (fun c a ha ↦ by
          rw [map_smul, ← smul_sub]
          exact SMulMemClass.smul_mem c ha)
        (fun a b _ _ ↦ by
          rw [map_mul]
          exact sub_mem (mul_mem_commutatorIdeal (φ a) (φ b)) (mul_mem_commutatorIdeal a b))
    refine NonUnitalAlgEquiv.ext fun x ↦ ?_
    refine NonAssocIdeal.Quotient.induction_on x fun a ↦ ?_
    rw [NonAssocAlg.modPowAut_mk, NonUnitalAlgEquiv.refl_apply,
      NonAssocIdeal.Quotient.mk_eq_mk_iff]
    exact hsub a
  · have hi := DFunLike.congr_fun h
      (NonAssocIdeal.Quotient.mk
        (NonAssocAlg.powIdeal K (MetabelianAnticommAlg K n) 2) (gen K i))
    rw [NonAssocAlg.modPowAut_mk, NonUnitalAlgEquiv.refl_apply,
      NonAssocIdeal.Quotient.mk_eq_mk_iff] at hi
    exact hi

/-- Non-vacuity witness for **Corollary 1**: for rank `3 ≤ n`, $\mathrm{IAut}(A)$
contains a nontrivial automorphism $\phi \ne 1$ (and hence $J(\phi) \ne 1$ in $SL_n(U)$), given
explicitly by $\phi(x_0) = x_0 + (x_2 x_1) x_0$ and $\phi(x_j) = x_j$ for $j \ne 0$. -/
theorem corollary1_nonvacuous_witness (K : Type*) (n : ℕ) [Field K] (hn : 3 ≤ n) :
    ∃ (φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n)
      (hφ : φ ∈ iaSubgroup K n), φ ≠ 1 ∧ jacobianMonoidHom ⟨φ, hφ⟩ ≠ 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₁, i₀] at hv
    omega
  have hi₂₀ : i₂ ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [i₂, i₀] at hv
    omega
  let idx : LeftNormedIndex n := ⟨i₂, i₁, Nat.one_lt_two, [i₀]⟩
  let f : MetabelianAnticommAlg K n := (gen K i₂ * gen K i₁) * gen K i₀
  have hf_eq : f = leftNormedMonomial K idx := rfl
  have hf_mem : f ∈ commutatorIdeal K n := by
    rw [hf_eq]
    exact leftNormedMonomial_mem_commutatorIdeal idx
  have hf_ne : f ≠ 0 := by
    rw [hf_eq]
    exact leftNormedMonomial_ne_zero K idx
  have hmul_f : (gen K i₂ * gen K i₁) * f = 0 :=
    mul_eq_zero_of_mem_commutatorIdeal (mul_mem_commutatorIdeal (gen K i₂) (gen K i₁)) hf_mem
  let toEnd : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
    endOfTuple (fun j ↦ if j = i₀ then gen K i₀ + f else gen K j)
  let invEnd : MetabelianAnticommAlg K n →ₙₐ[K] MetabelianAnticommAlg K n :=
    endOfTuple (fun j ↦ if j = i₀ then gen K i₀ - f else gen K j)
  have hto_gen : ∀ j : Fin n,
      toEnd (gen K j) = if j = i₀ then gen K i₀ + f else gen K j := fun j ↦
    endOfTuple_gen _ j
  have hinv_gen : ∀ j : Fin n,
      invEnd (gen K j) = if j = i₀ then gen K i₀ - f else gen K j := fun j ↦
    endOfTuple_gen _ j
  have hto_f : toEnd f = f := by
    dsimp only [f]
    rw [map_mul, map_mul]
    simp only [hto_gen, hi₂₀, hi₁₀, ↓reduceIte, mul_add, hmul_f, add_zero]
  have hinv_f : invEnd f = f := by
    dsimp only [f]
    rw [map_mul, map_mul]
    simp only [hinv_gen, hi₂₀, hi₁₀, ↓reduceIte, mul_sub, hmul_f, sub_zero]
  have hleft : invEnd.comp toEnd = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
    refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
    change invEnd (toEnd (gen K j)) = gen K j
    rw [hto_gen j]
    split_ifs with hj
    · subst hj
      rw [map_add, hinv_gen i₀]
      simp only [↓reduceIte, hinv_f, sub_add_cancel]
    · rw [hinv_gen j]
      simp only [hj, ↓reduceIte]
  have hright : toEnd.comp invEnd = NonUnitalAlgHom.id K (MetabelianAnticommAlg K n) := by
    refine FreeMetabelianAnticommAlgebra.hom_ext fun j ↦ ?_
    change toEnd (invEnd (gen K j)) = gen K j
    rw [hinv_gen j]
    split_ifs with hj
    · subst hj
      rw [map_sub, hto_gen i₀]
      simp only [↓reduceIte, hto_f, add_sub_cancel_right]
    · rw [hto_gen j]
      simp only [hj, ↓reduceIte]
  let φ : MetabelianAnticommAlg K n ≃ₙₐ[K] MetabelianAnticommAlg K n :=
    { toEnd with
      invFun := invEnd
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := fun x ↦ DFunLike.congr_fun hright x }
  have hφ_mem : φ ∈ iaSubgroup K n := by
    intro j
    change toEnd (gen K j) - gen K j ∈ commutatorIdeal K n
    rw [hto_gen j]
    split_ifs with hj
    · subst hj
      rw [add_sub_cancel_left]
      exact hf_mem
    · rw [sub_self]
      exact zero_mem _
  have hφ_ne : φ ≠ 1 := by
    intro h1
    have hgen : φ (gen K i₀) = gen K i₀ :=
      DFunLike.congr_fun h1 (gen K i₀)
    change toEnd (gen K i₀) = gen K i₀ at hgen
    rw [hto_gen i₀] at hgen
    simp only [↓reduceIte, add_eq_left] at hgen
    exact hf_ne hgen
  refine ⟨φ, hφ_mem, hφ_ne, fun hj1 ↦ ?_⟩
  have hsub1 : (⟨φ, hφ_mem⟩ : iaSubgroup K n) = 1 :=
    corollary1_jacobian_iaut_embedding (hj1.trans (map_one jacobianMonoidHom).symm)
  exact hφ_ne (congrArg Subtype.val hsub1)

end IAAndCorollary1

end Papers.arxiv_2512_11688

end
