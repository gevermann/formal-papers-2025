module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motaz Mokatren, "On composition of
   muiltivariable formal power series", arXiv:2504.04433, https://arxiv.org/abs/2504.04433.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04433.Basic

/-!
# Multivariate Formal Power Series Composition Definitions

This module formalizes the core definitions and linearity properties of univariate-outer and
multivariate formal power series composition in Section 3 (Definitions 13 and 15–17) of Motaz
Mokatren, *On composition of muiltivariable formal power series* (`arXiv:2504.04433v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_04433.HasUniFormalComp`, `Papers.arxiv_2504_04433.uniFormalComp`:
  formal composition $g \circ f$ of a univariate series $g \in R\llbracket x \rrbracket$ with a
  multivariate series $f \in R\llbracket x_1, \ldots, x_n \rrbracket$.
- `Papers.arxiv_2504_04433.fpsMonomial`, `Papers.arxiv_2504_04433.pderiv_fpsMonomial`:
  power series monomials $G^\alpha = g_1^{\alpha_1} \cdots g_n^{\alpha_n}$ and their formal
  partial derivative formula.
- `Papers.arxiv_2504_04433.formalCompPartialSum`, `Papers.arxiv_2504_04433.HasFormalComp`,
  `Papers.arxiv_2504_04433.formalComp`, `Papers.arxiv_2504_04433.HasFormalVecComp`,
  `Papers.arxiv_2504_04433.formalVecComp`:
  rectangular partial sums, coefficientwise `Filter.atTop` convergence predicates, and formal
  composites $f \circ G$ and $F \circ G$.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.04433v1`):

- **Section 3, Definition 13** (`main.tex`, lines 221–225):
  `HasUniFormalComp`, `hasUniFormalComp_def`, `hasUniFormalComp_iff`, `uniFormalComp`,
  `uniFormalComp_def`, `coeff_uniFormalComp`, `tendsto_coeff_uniFormalComp`,
  `uniFormalComp_eq_of_tendsto`, `errata_uniFormalComp_sq_X_ne_coeff_pow`.
- **Section 3, Definition 15** (`main.tex`, lines 230–233):
  `fpsMonomial`, `fpsMonomial_def`, `fpsMonomial_zero`, `fpsMonomial_single`, `fpsMonomial_add`,
  `fpsMonomial_eq_prod`, `fpsMonomial_X`, `pderiv_fpsMonomial`.
- **Section 3, Definitions 16–17** (`main.tex`, lines 235–248):
  `formalCompPartialSum`, `HasFormalComp`, `formalComp`, `formalComp_add`, `formalComp_smul`,
  `HasFormalVecComp`, `formalVecComp`.

## Formalization Notes

- **Display typo in univariate-outer composition (`main.tex`, line 223, `arXiv:2504.04433v1`)**:
  Line 223 prints $b_n a_\alpha^n$ in place of $b_n (f^n)_\alpha$ (citing Definition 2.8 of
  Bugajewski–Galimberti–Maćkowiak). For $g(x) = x^2$ and $f(x_1) = x_1$, $(g \circ f)_2 =
  (f^2)_2 = 1 \neq 0 = (a_2)^2$ (`errata_uniFormalComp_sq_X_ne_coeff_pow`); `uniFormalComp` uses
  `coeff α (f ^ m)`.
- **Outer vector dimension subscript (`main.tex`, lines 245–247, `arXiv:2504.04433v1`)**:
  For $F = (f_1, \ldots, f_m)$, line 247 writes $(f_1 \circ G, \ldots, f_n \circ G)$ with final
  subscript $n$ in place of $m$; `formalVecComp` indexes the outer family by an arbitrary type `ι`.
-/

public section

namespace Papers.arxiv_2504_04433

open Filter MvPowerSeries

/-! ### 1. Univariate-outer formal composition -/

section UniFormalComp

variable {σ R : Type*} [CommSemiring R] [TopologicalSpace R]

/-- Convergence predicate for the formal composition $g \circ f$ of a univariate formal power
series $g \in R\llbracket x \rrbracket$ with a multivariate formal power series $f$: for every
multi-index $\alpha$, the partial sums $\sum_{m=0}^N b_m (f^m)_\alpha$ converge in $R$. -/
def HasUniFormalComp (g : PowerSeries R) (f : MvPowerSeries σ R) : Prop :=
  ∀ α : σ →₀ ℕ, ∃ c : R,
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m))
      atTop (nhds c)

/-- Definitional expansion of `HasUniFormalComp`. -/
theorem hasUniFormalComp_def (g : PowerSeries R) (f : MvPowerSeries σ R) :
    HasUniFormalComp g f =
      (∀ α : σ →₀ ℕ, ∃ c : R,
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m))
          atTop (nhds c)) := by
  rfl

/-- Characterization of `HasUniFormalComp`. -/
@[grind =]
theorem hasUniFormalComp_iff {g : PowerSeries R} {f : MvPowerSeries σ R} :
    HasUniFormalComp g f ↔
      ∀ α : σ →₀ ℕ, ∃ c : R,
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m))
          atTop (nhds c) := by
  rfl

/-- The formal composite $g \circ f$ of a univariate power series $g$ with a multivariate power
series $f$, defined coefficientwise by the limit of $\sum_{m=0}^N b_m (f^m)_\alpha$. -/
noncomputable def uniFormalComp (g : PowerSeries R) (f : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  fun α ↦ limUnder atTop
    (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m))

/-- Definitional formula for `uniFormalComp`. -/
theorem uniFormalComp_def (g : PowerSeries R) (f : MvPowerSeries σ R) :
    uniFormalComp g f =
      fun α ↦ limUnder atTop
        (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m)) := by
  rfl

/-- Coefficientwise formula for `uniFormalComp g f`. -/
@[simp, grind =]
theorem coeff_uniFormalComp (g : PowerSeries R) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (uniFormalComp g f) =
      limUnder atTop
        (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m)) := by
  rfl

/-- In a Hausdorff coefficient ring, `HasUniFormalComp g f` implies that the partial sums converge
to `coeff α (uniFormalComp g f)` for every multi-index `α`. -/
theorem tendsto_coeff_uniFormalComp [T2Space R] {g : PowerSeries R} {f : MvPowerSeries σ R}
    (h : HasUniFormalComp g f) (α : σ →₀ ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m))
      atTop (nhds (coeff α (uniFormalComp g f))) := by
  rcases h α with ⟨c, hc⟩
  rwa [coeff_uniFormalComp, hc.limUnder_eq]

/-- Uniqueness of `uniFormalComp` from coefficientwise convergence in a Hausdorff space. -/
theorem uniFormalComp_eq_of_tendsto [T2Space R] {g : PowerSeries R}
    {f h : MvPowerSeries σ R}
    (ht : ∀ α : σ →₀ ℕ, Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m g * coeff α (f ^ m))
      atTop (nhds (coeff α h))) :
    uniFormalComp g f = h := by
  ext α
  rw [coeff_uniFormalComp, (ht α).limUnder_eq]

/-- Discrepancy witness for the Hadamard-power typo $b_m (a_\alpha)^m$ vs $b_m (f^m)_\alpha$: for
$g(x) = x^2$ and $f(x_1) = x_1$ over any nontrivial Hausdorff semiring, the degree-$2$ coefficient
of $g \circ f = x_1^2$ is $1$, whereas $\sum_{m=0}^2 b_m (a_2)^m = 0$. -/
theorem errata_uniFormalComp_sq_X_ne_coeff_pow [Nontrivial R] [T2Space R] :
    coeff (Finsupp.single (0 : Fin 1) 2)
        (uniFormalComp (PowerSeries.X ^ 2 : PowerSeries R) (X 0 : MvPowerSeries (Fin 1) R)) ≠
      ∑ m ∈ Finset.range 3,
        PowerSeries.coeff m (PowerSeries.X ^ 2 : PowerSeries R) *
          coeff (Finsupp.single (0 : Fin 1) 2) (X 0 : MvPowerSeries (Fin 1) R) ^ m := by
  have hcomp :
      uniFormalComp (PowerSeries.X ^ 2 : PowerSeries R) (X 0 : MvPowerSeries (Fin 1) R) =
        X 0 ^ 2 := by
    refine uniFormalComp_eq_of_tendsto fun α ↦ ?_
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN ↦ ?_
    rw [Finset.sum_eq_single 2]
    · simp
    · intro m _ hm
      simp [PowerSeries.coeff_X_pow, hm]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by omega))).elim
  have hlhs : coeff (Finsupp.single (0 : Fin 1) 2) (X 0 ^ 2 : MvPowerSeries (Fin 1) R) = 1 := by
    simp [coeff_X_pow]
  have hc0 : coeff (Finsupp.single (0 : Fin 1) 2) (X 0 : MvPowerSeries (Fin 1) R) = 0 := by
    rw [coeff_X, ite_eq_right_iff]
    intro h
    have h2 : (2 : ℕ) = 1 := by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
    omega
  rw [hcomp, hlhs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_X_pow, hc0]

end UniFormalComp

/-! ### 2. Formal power series monomials $G^\alpha$ -/

section FpsMonomial

variable {ι σ R : Type*} [CommSemiring R]

/-- Formal power series monomial $G^\alpha = \prod_i G_i^{\alpha_i}$ associated to a family `G`
and multi-index `α`. -/
noncomputable def fpsMonomial (G : ι → MvPowerSeries σ R) (α : ι →₀ ℕ) : MvPowerSeries σ R :=
  α.prod fun i k ↦ G i ^ k

/-- Definitional formula for `fpsMonomial`. -/
theorem fpsMonomial_def (G : ι → MvPowerSeries σ R) (α : ι →₀ ℕ) :
    fpsMonomial G α = α.prod fun i k ↦ G i ^ k := by
  rfl

/-- Evaluating `fpsMonomial G` at the zero multi-index yields `1`. -/
@[simp, grind =]
theorem fpsMonomial_zero (G : ι → MvPowerSeries σ R) :
    fpsMonomial G 0 = 1 :=
  Finsupp.prod_zero_index

/-- Evaluating `fpsMonomial G` at `Finsupp.single i k` yields `G i ^ k`. -/
@[simp, grind =]
theorem fpsMonomial_single (G : ι → MvPowerSeries σ R) (i : ι) (k : ℕ) :
    fpsMonomial G (Finsupp.single i k) = G i ^ k :=
  Finsupp.prod_single_index (pow_zero _)

/-- Multiplicativity $G^{\alpha + \beta} = G^\alpha G^\beta$ of `fpsMonomial`. -/
theorem fpsMonomial_add (G : ι → MvPowerSeries σ R) (α β : ι →₀ ℕ) :
    fpsMonomial G (α + β) = fpsMonomial G α * fpsMonomial G β :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Over a finite index type `ι`, `fpsMonomial G α` equals $\prod_{i \in \iota} G_i^{\alpha_i}$. -/
theorem fpsMonomial_eq_prod [Fintype ι] (G : ι → MvPowerSeries σ R) (α : ι →₀ ℕ) :
    fpsMonomial G α = ∏ i : ι, G i ^ α i :=
  α.prod_fintype _ fun _ ↦ pow_zero _

/-- Evaluating `fpsMonomial` on the coordinate variables `X` gives the standard monomial `X^α`. -/
theorem fpsMonomial_X (α : σ →₀ ℕ) :
    fpsMonomial (X : σ → MvPowerSeries σ R) α = monomial α 1 :=
  (MvPowerSeries.monomial_one_eq α).symm

/-- Partial derivative formula for a power series monomial over a finite index type:
$D_j(G^\alpha) = \sum_i \alpha_i G^{\alpha - e_i} D_j(G_i)$. -/
theorem pderiv_fpsMonomial [Fintype ι] (j : σ) (G : ι → MvPowerSeries σ R) (α : ι →₀ ℕ) :
    pderiv j (fpsMonomial G α) =
      ∑ i : ι, (α i : MvPowerSeries σ R) *
        fpsMonomial G (α - Finsupp.single i 1) * pderiv j (G i) := by
  classical
  rw [fpsMonomial_eq_prod, pderiv_fintype_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hαi : α i = 0
  · simp [hαi]
  · rw [pderiv_pow, fpsMonomial_eq_prod]
    have hprod :
        ∏ l : ι, G l ^ ((α - Finsupp.single i (1 : ℕ) : ι →₀ ℕ) l) =
          G i ^ (α i - 1) * ∏ l ∈ Finset.univ.erase i, G l ^ α l := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_erase] at hl
        grind [Finsupp.tsub_apply, Finsupp.single_eq_of_ne]
    rw [hprod]
    ring

end FpsMonomial

/-! ### 3. Multivariate formal composition $f \circ G$ and vector composition $F \circ G$ -/

section FormalComp

variable {n : ℕ} {σ R : Type*} [CommSemiring R]

/-- Rectangular partial sum $\sum_{\alpha \le \beta} a_\alpha G^\alpha$ of the formal composition
$f \circ G$. -/
noncomputable def formalCompPartialSum (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) (β : Fin n →₀ ℕ) : MvPowerSeries σ R :=
  ∑ α ∈ Finset.Iic β, C (coeff α f) * fpsMonomial G α

/-- Definitional formula for `formalCompPartialSum`. -/
theorem formalCompPartialSum_def (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) (β : Fin n →₀ ℕ) :
    formalCompPartialSum f G β = ∑ α ∈ Finset.Iic β, C (coeff α f) * fpsMonomial G α := by
  rfl

/-- Coefficient of `formalCompPartialSum f G β` at multi-index `γ`. -/
@[simp, grind =]
theorem coeff_formalCompPartialSum (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) (β : Fin n →₀ ℕ) (γ : σ →₀ ℕ) :
    coeff γ (formalCompPartialSum f G β) =
      ∑ α ∈ Finset.Iic β, coeff α f * coeff γ (fpsMonomial G α) := by
  simp [formalCompPartialSum, map_sum, coeff_C_mul]

/-- Convergence predicate for the multivariate formal composition $f \circ G$: for every target
multi-index $\gamma$, the partial-sum coefficients `coeff γ (formalCompPartialSum f G β)` converge
along `Filter.atTop` in `R`. -/
def HasFormalComp [TopologicalSpace R] (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) : Prop :=
  ∀ γ : σ →₀ ℕ, ∃ c : R,
    Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β)) atTop (nhds c)

/-- Definitional expansion of `HasFormalComp`. -/
theorem hasFormalComp_def [TopologicalSpace R] (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) :
    HasFormalComp f G =
      (∀ γ : σ →₀ ℕ, ∃ c : R,
        Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β)) atTop (nhds c)) := by
  rfl

/-- Characterization of `HasFormalComp`. -/
@[grind =]
theorem hasFormalComp_iff [TopologicalSpace R] {f : MvPowerSeries (Fin n) R}
    {G : Fin n → MvPowerSeries σ R} :
    HasFormalComp f G ↔
      ∀ γ : σ →₀ ℕ, ∃ c : R,
        Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β)) atTop (nhds c) := by
  rfl

/-- The multivariate formal composite $f \circ G$, defined coefficientwise by the `Filter.atTop`
limit of `coeff γ (formalCompPartialSum f G β)`. -/
noncomputable def formalComp [TopologicalSpace R] (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun γ ↦ limUnder atTop (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β))

/-- Definitional formula for `formalComp`. -/
theorem formalComp_def [TopologicalSpace R] (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) :
    formalComp f G =
      fun γ ↦ limUnder atTop (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β)) := by
  rfl

/-- Coefficientwise formula for `formalComp f G`. -/
@[simp, grind =]
theorem coeff_formalComp [TopologicalSpace R] (f : MvPowerSeries (Fin n) R)
    (G : Fin n → MvPowerSeries σ R) (γ : σ →₀ ℕ) :
    coeff γ (formalComp f G) =
      limUnder atTop (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β)) := by
  rfl

/-- In a Hausdorff coefficient ring, `HasFormalComp f G` implies that the partial-sum coefficients
converge to `coeff γ (formalComp f G)` along `Filter.atTop`. -/
theorem tendsto_coeff_formalComp [TopologicalSpace R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (h : HasFormalComp f G) (γ : σ →₀ ℕ) :
    Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β))
      atTop (nhds (coeff γ (formalComp f G))) := by
  rcases h γ with ⟨c, hc⟩
  rwa [coeff_formalComp, hc.limUnder_eq]

/-- Uniqueness of `formalComp f G` from coefficientwise convergence in a Hausdorff space. -/
theorem formalComp_eq_of_tendsto [TopologicalSpace R] [T2Space R]
    {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R} {h : MvPowerSeries σ R}
    (ht : ∀ γ : σ →₀ ℕ,
      Tendsto (fun β : Fin n →₀ ℕ ↦ coeff γ (formalCompPartialSum f G β))
        atTop (nhds (coeff γ h))) :
    formalComp f G = h := by
  ext γ
  rw [coeff_formalComp, (ht γ).limUnder_eq]

/-- `HasFormalComp` is closed under addition in the outer power series when `R` has continuous
addition. -/
theorem HasFormalComp.add [TopologicalSpace R] [ContinuousAdd R]
    {f₁ f₂ : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (h₁ : HasFormalComp f₁ G) (h₂ : HasFormalComp f₂ G) :
    HasFormalComp (f₁ + f₂) G := fun γ ↦ by
  rcases h₁ γ with ⟨c₁, hc₁⟩
  rcases h₂ γ with ⟨c₂, hc₂⟩
  refine ⟨c₁ + c₂, ?_⟩
  have h := hc₁.add hc₂
  simpa only [coeff_formalCompPartialSum, map_add, add_mul, Finset.sum_add_distrib] using h

/-- Additivity $(f_1 + f_2) \circ G = f_1 \circ G + f_2 \circ G$ when both compositions exist. -/
theorem formalComp_add [TopologicalSpace R] [T2Space R] [ContinuousAdd R]
    {f₁ f₂ : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (h₁ : HasFormalComp f₁ G) (h₂ : HasFormalComp f₂ G) :
    formalComp (f₁ + f₂) G = formalComp f₁ G + formalComp f₂ G :=
  formalComp_eq_of_tendsto fun γ ↦ by
    have h := (tendsto_coeff_formalComp h₁ γ).add (tendsto_coeff_formalComp h₂ γ)
    simpa only [coeff_formalCompPartialSum, map_add, add_mul, Finset.sum_add_distrib] using h

/-- `HasFormalComp` is closed under scalar multiplication in the outer series when `R` has
continuous multiplication. -/
theorem HasFormalComp.smul [TopologicalSpace R] [ContinuousMul R]
    (c : R) {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hf : HasFormalComp f G) : HasFormalComp (c • f) G := fun γ ↦ by
  rcases hf γ with ⟨a, ha⟩
  refine ⟨c * a, ?_⟩
  have h := ha.const_mul c
  simpa only [coeff_formalCompPartialSum, map_smul, smul_eq_mul, mul_assoc,
    Finset.mul_sum] using h

/-- Scalar linearity $(c \cdot f) \circ G = c \cdot (f \circ G)$ when `HasFormalComp f G` holds. -/
theorem formalComp_smul [TopologicalSpace R] [T2Space R] [ContinuousMul R]
    (c : R) {f : MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R}
    (hf : HasFormalComp f G) :
    formalComp (c • f) G = c • formalComp f G :=
  formalComp_eq_of_tendsto fun γ ↦ by
    have h := (tendsto_coeff_formalComp hf γ).const_mul c
    simpa only [coeff_formalCompPartialSum, map_smul, smul_eq_mul, mul_assoc,
      Finset.mul_sum] using h

/-- Componentwise convergence predicate for the formal composition $F \circ G$ of a family
$F : \iota \to R\llbracket x_1, \ldots, x_n \rrbracket$ with $G$. -/
def HasFormalVecComp {ι : Type*} [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) : Prop :=
  ∀ i : ι, HasFormalComp (F i) G

/-- Definitional expansion of `HasFormalVecComp`. -/
theorem hasFormalVecComp_def {ι : Type*} [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    HasFormalVecComp F G = ∀ i : ι, HasFormalComp (F i) G := by
  rfl

/-- Characterization of `HasFormalVecComp`. -/
@[simp, grind =]
theorem hasFormalVecComp_iff {ι : Type*} [TopologicalSpace R]
    {F : ι → MvPowerSeries (Fin n) R} {G : Fin n → MvPowerSeries σ R} :
    HasFormalVecComp F G ↔ ∀ i : ι, HasFormalComp (F i) G := by
  rfl

/-- Componentwise formal composition $F \circ G = (F_i \circ G)_{i \in \iota}$. -/
noncomputable def formalVecComp {ι : Type*} [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    ι → MvPowerSeries σ R :=
  fun i ↦ formalComp (F i) G

/-- Definitional formula for `formalVecComp`. -/
theorem formalVecComp_def {ι : Type*} [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) :
    formalVecComp F G = fun i ↦ formalComp (F i) G := by
  rfl

/-- Evaluation of `formalVecComp F G` at index `i`. -/
@[simp, grind =]
theorem formalVecComp_apply {ι : Type*} [TopologicalSpace R]
    (F : ι → MvPowerSeries (Fin n) R) (G : Fin n → MvPowerSeries σ R) (i : ι) :
    formalVecComp F G i = formalComp (F i) G := by
  rfl

end FormalComp

end Papers.arxiv_2504_04433
