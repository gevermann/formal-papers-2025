module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265, https://arxiv.org/abs/2508.14265, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14265.Defs

/-!
# Coordinate Projections, Property $(P_1^*)$, and Strict Maiorana–McFarland Membership

This module formalizes Section 5.3 (`Removing coordinates of permutations`, L1161–1276) of Kudin,
Pasalic, Polujan, Zhang, and Zhao, *"Almost Maiorana-McFarland bent functions"*
(`arXiv:2508.14265`), under standard Lean axioms:

1. **Constant-derivative subspace criterion for $(P_1^*)$ and coordinate projections**:
   Proves that if $\bigcap_{i} L^{(D_a \phi_i)} = \{0, a\}$ for every nonzero $a$, then $\phi$
   satisfies $(P_1^*)$, combines this with balancedness of nonzero components to obtain
   $2^{2k}$-to-$1$ mappings with property $(P_1^*)$, deduces the coordinate-projection corollary
   for permutations on $\mathbb{F}_2^{m+k}$, and proves preservation of absence of nonzero linear
   structures on nonzero components under coordinate removal.
2. **Explicit $8$-variable non-bent $(P_1^*)$ example from an APN permutation**:
   Constructs the explicit $4$-to-$1$ cubic mapping $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$
   obtained by projecting the APN permutation $y \mapsto y^{14}$ on $\mathbb{F}_{2^5}$, verifies
   that $\phi$ satisfies the intersection criterion, property $(P_1^*)$, and absence of nonzero
   linear structures on all nonzero components, deduces that for every Boolean function
   $h : \mathbb{F}_2^5 \to \mathbb{F}_2$ the canonical subspace
   $\mathbb{F}_2^3 \times \{0_5\}$ is the unique maximal $3$-dimensional $\mathcal{M}$-subspace of
   $f(x, y) = x \cdot \phi(y) + h(y)$, exhibits $\phi^{-1}(0_3)$ explicitly as a non-flat
   $4$-element subset, and proves that $f$ is never bent for any $h$.
3. **Strict Maiorana–McFarland membership inside $\mathcal{GMM}_{m+1}$ and affine disguising**:
   Proves the complete characterization of when a function in $\mathcal{GMM}_{m+1}$ belongs to the
   strict Maiorana–McFarland class $\mathcal{M}$ (independence of $\phi$ from the first coordinate
   together with balancedness of $y \mapsto h(0, y) + h(1, y)$ and bijectivity of its extension of
   $\phi$), verifies the explicit $8$-variable example in $\mathcal{GMM}_5 \cap \mathcal{M}$, and
   proves that affine-equivalent disguises $\phi' = A \circ \phi \circ B$ always yield functions
   in the completed class $\mathcal{M}^\#$.

## Main declarations

- `Papers.arxiv_2508_14265.hasPropP1Star_of_iInf_constDerivSubspace_eq_pair`,
  `isRegularFiber_and_hasPropP1Star_of_balanced_of_iInf_constDerivSubspace`,
  `Papers.arxiv_2508_14265.hasPropP1Star_coordProj_of_bijective`,
  `Papers.arxiv_2508_14265.hasNoNonzeroLinearStructures_dotProduct_coordProj`.
- `Papers.arxiv_2508_14265.ex59Phi`,
  `Papers.arxiv_2508_14265.isRegularFiber_ex59Phi`,
  `Papers.arxiv_2508_14265.iInf_constDerivSubspace_ex59Phi`,
  `Papers.arxiv_2508_14265.hasPropP1Star_ex59Phi`,
  `Papers.arxiv_2508_14265.hasNoNonzeroLinearStructures_dotProduct_ex59Phi`,
  `Papers.arxiv_2508_14265.unique_maximal_mSubspace_almostMMForm_ex59Phi`,
  `Papers.arxiv_2508_14265.fiberFinset_ex59Phi_zero`,
  `Papers.arxiv_2508_14265.not_isTwoDimAffineFlat_ex59Phi_zero`,
  `Papers.arxiv_2508_14265.not_isTwoFlatPartition_ex59Phi`,
  `Papers.arxiv_2508_14265.not_isBentZMod2_almostMMForm_ex59Phi`.
- `Papers.arxiv_2508_14265.almostMMForm_mem_mmClass_iff`,
  `Papers.arxiv_2508_14265.mem_mmClass_iff_exists_almostMMForm`,
  `Papers.arxiv_2508_14265.mem_mmClass_iff_forall_almostMMForm_of_mem_gmmClass`,
  `Papers.arxiv_2508_14265.ex511Phi`, `Papers.arxiv_2508_14265.ex511H`,
  `Papers.arxiv_2508_14265.almostMMForm_ex511_eq_equalMMForm`,
  `Papers.arxiv_2508_14265.almostMMForm_ex511_mem_mmClass`,
  `Papers.arxiv_2508_14265.exists_bent_and_forall_mem_mmCompletedClass_of_affineEquiv`.

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265`, Section 5.3, L1161–1276):

- Theorem 5.7 (`\label{th:mappingswithp1*}`, L1167–1178):
  `hasPropP1Star_of_iInf_constDerivSubspace_eq_pair`,
  `isRegularFiber_and_hasPropP1Star_of_balanced_of_iInf_constDerivSubspace`.
- Corollary 5.8 (`\label{cor:inheritingP1}`, L1179–1184) & prose (L1186–1187):
  `hasPropP1Star_coordProj_of_bijective`,
  `hasNoNonzeroLinearStructures_dotProduct_coordProj`,
  `unique_canonicalEvenMSubspace_of_hasPropP1Star_of_dotProduct_firstDeriv_ne_zero`.
- Example 5.9 (`\label{ex:P1extnotbent}`, L1193–1206):
  `ex59Phi`, `isRegularFiber_ex59Phi`, `iInf_constDerivSubspace_ex59Phi`,
  `hasPropP1Star_ex59Phi`, `hasNoNonzeroLinearStructures_dotProduct_ex59Phi`,
  `exists_dotProduct_firstDeriv_ex59Phi_ne_zero`,
  `unique_maximal_mSubspace_almostMMForm_ex59Phi`, `fiberFinset_ex59Phi_zero`,
  `not_isTwoDimAffineFlat_ex59Phi_zero`, `not_isTwoFlatPartition_ex59Phi`,
  `not_isBentZMod2_almostMMForm_ex59Phi`.
- Proposition 5.10 (`\label{prop:f_in_MM}`, L1215–1243):
  `almostMMForm_mem_mmClass_iff`,
  `isTwoFlatPartition_and_hasOddFiberWeights_of_almostMMForm_mem_mmClass`,
  `mem_mmClass_iff_exists_almostMMForm`,
  `mem_mmClass_iff_forall_almostMMForm_of_mem_gmmClass`.
- Example 5.11 (L1245–1264):
  `ex511Phi`, `ex511H`, `ex511Pi`, `ex511G`, `ex511Phi_cons_eq`, `bijective_ex511Pi`,
  `almostMMForm_ex511_eq_equalMMForm`, `almostMMForm_ex511_mem_mmClass`,
  `isBentZMod2_almostMMForm_ex511`.
- Remark 5.12 (L1267–1269):
  `almostMMForm_affineEquiv_mem_mmCompletedClass_of_isBentZMod2`,
  `isEAEquivalent_almostMMForm_affineEquiv`,
  `exists_bent_and_forall_mem_mmCompletedClass_of_affineEquiv`.

## Formalization Notes

None in Section 5.3.
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

/-! ### Constant-Derivative Subspace Criterion for $(P_1^*)$ and Coordinate Projections -/

private lemma secondDeriv_coord_apply {V : Type*} [AddCommGroup V] {q : ℕ}
    (a b : V) (φ : V → (Fin q → ZMod 2)) (y : V) (i : Fin q) :
    secondDeriv a b (fun z ↦ φ z i) y = secondDeriv a b φ y i := by
  rw [secondDeriv_apply, secondDeriv_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]

/-- Sufficient intersection criterion for property $(P_1^*)$: if for every nonzero direction
$a \in \mathbb{F}_2^p$, the intersection $\bigcap_{i} L^{(D_a \phi_i)}$ of the constant-derivative
subspaces of the coordinate derivatives $D_a \phi_i$ equals $\{0, a\}$, then
$\phi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ satisfies $(P_1^*)$. -/
theorem hasPropP1Star_of_iInf_constDerivSubspace_eq_pair {p q : ℕ}
    {φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)}
    (hL : ∀ a : Fin p → ZMod 2, a ≠ 0 →
      ((⨅ i : Fin q, constDerivSubspace (firstDeriv a (fun y ↦ φ y i)) :
        Submodule (ZMod 2) (Fin p → ZMod 2)) : Set (Fin p → ZMod 2)) = {0, a}) :
    HasPropP1Star φ := by
  rw [hasPropP1Star_iff_forall_ne]
  intro a b ha hb hab hsd0
  have hb_mem : b ∈ (⨅ i : Fin q, constDerivSubspace (firstDeriv a (fun y ↦ φ y i)) :
      Submodule (ZMod 2) (Fin p → ZMod 2)) := by
    rw [Submodule.mem_iInf]
    intro i
    rw [mem_constDerivSubspace_iff, isConstDerivDir_iff]
    refine ⟨0, fun y ↦ ?_⟩
    rw [← secondDeriv_def, secondDeriv_coord_apply, secondDeriv_comm b a φ]
    exact congr_fun (congr_fun hsd0 y) i
  have hb_pair : b ∈ ({0, a} : Set (Fin p → ZMod 2)) := hL a ha ▸ hb_mem
  rcases hb_pair with rfl | rfl
  · exact hb rfl
  · exact hab.symm rfl

/-- For $k \le m$, if $\phi : \mathbb{F}_2^{m+k} \to \mathbb{F}_2^{m-k}$ has balanced nonzero
component functions $c \cdot \phi$ ($c \ne 0$) and satisfies
$\bigcap_{i} L^{(D_a \phi_i)} = \{0, a\}$ for every nonzero $a \in \mathbb{F}_2^{m+k}$, then
$\phi$ is $2^{2k}$-to-$1$ and satisfies property $(P_1^*)$. -/
theorem isRegularFiber_and_hasPropP1Star_of_balanced_of_iInf_constDerivSubspace {m k : ℕ}
    (hk : k ≤ m) {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)}
    (hbal : ∀ c : Fin (m - k) → ZMod 2, c ≠ 0 → IsBalancedZMod2 (fun y ↦ dotProduct c (φ y)))
    (hL : ∀ a : Fin (m + k) → ZMod 2, a ≠ 0 →
      ((⨅ i : Fin (m - k), constDerivSubspace (firstDeriv a (fun y ↦ φ y i)) :
        Submodule (ZMod 2) (Fin (m + k) → ZMod 2)) : Set (Fin (m + k) → ZMod 2)) = {0, a}) :
    IsRegularFiber (2 ^ (2 * k)) φ ∧ HasPropP1Star φ := by
  have hreg : IsRegularFiber (2 ^ ((m + k) - (m - k))) φ :=
    (isRegularFiber_iff_forall_isBalancedZMod2_dotProduct (by omega) φ).mpr hbal
  rw [show (m + k) - (m - k) = 2 * k by omega] at hreg
  exact ⟨hreg, hasPropP1Star_of_iInf_constDerivSubspace_eq_pair hL⟩

/-- Coordinate-projection inheritance of $(P_1^*)$ and fiber regularity from a permutation
$\Phi : \mathbb{F}_2^{m+k} \to \mathbb{F}_2^{m+k}$ ($k \le m$): given an injection
$\iota : \mathrm{Fin}\,(m - k) \hookrightarrow \mathrm{Fin}\,(m + k)$ whose selected coordinates
satisfy $\bigcap_{i} L^{(D_a \Phi_{\iota(i)})} = \{0, a\}$ for every nonzero $a$, the projected
mapping $\phi(y)_i = \Phi(y)_{\iota(i)}$ has balanced nonzero components, is $2^{2k}$-to-$1$, and
satisfies $(P_1^*)$. -/
theorem hasPropP1Star_coordProj_of_bijective {m k : ℕ} (hk : k ≤ m)
    {Φ : (Fin (m + k) → ZMod 2) → (Fin (m + k) → ZMod 2)} (hΦ : Function.Bijective Φ)
    (ι : Fin (m - k) ↪ Fin (m + k))
    (hL : ∀ a : Fin (m + k) → ZMod 2, a ≠ 0 →
      ((⨅ i : Fin (m - k), constDerivSubspace (firstDeriv a (fun y ↦ Φ y (ι i))) :
        Submodule (ZMod 2) (Fin (m + k) → ZMod 2)) : Set (Fin (m + k) → ZMod 2)) = {0, a}) :
    (∀ c : Fin (m - k) → ZMod 2, c ≠ 0 →
        IsBalancedZMod2 (fun y ↦ dotProduct c (fun i ↦ Φ y (ι i)))) ∧
      IsRegularFiber (2 ^ (2 * k)) (fun y i ↦ Φ y (ι i)) ∧
      HasPropP1Star (fun y i ↦ Φ y (ι i)) := by
  have hbal : ∀ c : Fin (m - k) → ZMod 2, c ≠ 0 →
      IsBalancedZMod2 (fun y ↦ dotProduct c (fun i ↦ Φ y (ι i))) :=
    fun _ hc ↦ isBalancedZMod2_dotProduct_coordProj_of_bijective hΦ ι hc
  exact ⟨hbal, isRegularFiber_and_hasPropP1Star_of_balanced_of_iInf_constDerivSubspace hk hbal hL⟩

/-- Removing coordinates preserves absence of nonzero linear structures on nonzero component
functions: if every nonzero linear combination $c \cdot \Phi$ of
$\Phi : \mathbb{F}_2^p \to \mathbb{F}_2^p$ has no nonzero linear structures, then for any
coordinate embedding $\iota : \mathrm{Fin}\,q \hookrightarrow \mathrm{Fin}\,p$ and nonzero
$c \in \mathbb{F}_2^q$, the projected component $y \mapsto c \cdot (\Phi(y) \circ \iota)$ also has
no nonzero linear structures. -/
theorem hasNoNonzeroLinearStructures_dotProduct_coordProj {p q : ℕ}
    {Φ : (Fin p → ZMod 2) → (Fin p → ZMod 2)}
    (hΦ : ∀ c : Fin p → ZMod 2, c ≠ 0 →
      HasNoNonzeroLinearStructures (fun y ↦ dotProduct c (Φ y)))
    (ι : Fin q ↪ Fin p) {c : Fin q → ZMod 2} (hc : c ≠ 0) :
    HasNoNonzeroLinearStructures (fun y ↦ dotProduct c (fun i ↦ Φ y (ι i))) := by
  let c' : Fin p → ZMod 2 := ∑ i : Fin q, c i • Pi.single (ι i) 1
  have hc' : c' ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin q, c i₀ ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    intro h0
    have hval := congr_fun h0 (ι i₀)
    simp only [c', Finset.sum_apply, Pi.smul_apply, Pi.single_apply, ι.injective.eq_iff,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi)
      (fun h ↦ absurd (Finset.mem_univ i₀) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hval
    exact hi₀ hval
  have hdot : (fun y ↦ dotProduct c (fun i ↦ Φ y (ι i))) = fun y ↦ dotProduct c' (Φ y) := by
    ext y
    simp only [c', dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hdot]
  exact hΦ c' hc'

/-- If $\phi : \mathbb{F}_2^{m+k} \to \mathbb{F}_2^{m-k}$ ($k + 2 \le m$) satisfies $(P_1^*)$ and
no nonzero derivative $D_{a_2} \phi$ is orthogonal to a nonzero vector
$a_1 \in \mathbb{F}_2^{m-k}$, then for every $h : \mathbb{F}_2^{m+k} \to \mathbb{F}_2$, every
$\mathcal{M}$-subspace of $f(x, y) = x \cdot \phi(y) + h(y)$ has dimension at most $m - k$ and
$\mathbb{F}_2^{m-k} \times \{0_{m+k}\}$ is the unique $(m - k)$-dimensional $\mathcal{M}$-subspace
of $f$. -/
theorem unique_canonicalEvenMSubspace_of_hasPropP1Star_of_dotProduct_firstDeriv_ne_zero
    {m k : ℕ} (hmk : k + 2 ≤ m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)} (hφ : HasPropP1Star φ)
    (hderiv : ∀ (a₁ : Fin (m - k) → ZMod 2), a₁ ≠ 0 →
      ∀ (a₂ : Fin (m + k) → ZMod 2), a₂ ≠ 0 →
        ∃ y : Fin (m + k) → ZMod 2, dotProduct a₁ (firstDeriv a₂ φ y) ≠ 0)
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsMSubspace (evenMMForm (by omega : k ≤ m) φ h) V →
          Module.finrank (ZMod 2) V ≤ m - k) ∧
      (∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m - k →
          IsMSubspace (evenMMForm (by omega : k ≤ m) φ h) V →
            V = canonicalEvenMSubspace m k (by omega : k ≤ m)) := by
  have hk : k < m := by omega
  refine ⟨fun V hV ↦ finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm hk (by omega) hφ h hV,
    (unique_canonicalEvenMSubspace_evenMMForm_iff hk hφ h).mpr ?_⟩
  rintro ⟨b₂, U, hb₂, hUdim, horth⟩
  have hUne : U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hUdim; omega
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
  obtain ⟨y, hy⟩ := hderiv u hu0 b₂ hb₂
  exact hy (horth u huU y)

/-! ### Explicit $8$-Variable Non-Bent $(P_1^*)$ Construction from an APN Permutation -/

/-- Explicit $4$-to-$1$ cubic mapping $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ obtained by
taking the first three coordinates of the APN power permutation $y \mapsto y^{14}$ on
$\mathbb{F}_{2^5}$. -/
def ex59Phi (y : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 0 * y 1 * y 4 + y 0 * y 2 * y 3 + y 0 * y 3 * y 4 + y 0 * y 4 + y 0 +
      y 1 * y 2 * y 4 + y 1 * y 3 + y 1 * y 4 + y 1 + y 2 * y 3 * y 4 + y 2 * y 3 +
      y 3 * y 4 + y 3 + y 4,
    y 0 * y 1 * y 2 + y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 1 * y 2 * y 4 +
      y 1 * y 3 * y 4 + y 1 * y 3 + y 1 * y 4 + y 2 * y 3 * y 4 + y 2 * y 3 +
      y 2 * y 4 + y 2 + y 3,
    y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 + y 0 * y 2 * y 4 +
      y 0 * y 3 + y 1 * y 2 * y 3 + y 1 * y 3 * y 4 + y 1 * y 3 + y 1 * y 4 +
      y 1 + y 2 + y 3]

lemma ex59Phi_def :
    ex59Phi = fun y ↦
      ![y 0 * y 1 * y 4 + y 0 * y 2 * y 3 + y 0 * y 3 * y 4 + y 0 * y 4 + y 0 +
          y 1 * y 2 * y 4 + y 1 * y 3 + y 1 * y 4 + y 1 + y 2 * y 3 * y 4 + y 2 * y 3 +
          y 3 * y 4 + y 3 + y 4,
        y 0 * y 1 * y 2 + y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 1 * y 2 * y 4 +
          y 1 * y 3 * y 4 + y 1 * y 3 + y 1 * y 4 + y 2 * y 3 * y 4 + y 2 * y 3 +
          y 2 * y 4 + y 2 + y 3,
        y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 + y 0 * y 2 * y 4 +
          y 0 * y 3 + y 1 * y 2 * y 3 + y 1 * y 3 * y 4 + y 1 * y 3 + y 1 * y 4 +
          y 1 + y 2 + y 3] := by rfl

@[simp, grind =] lemma ex59Phi_zero (y : Fin 5 → ZMod 2) :
    ex59Phi y 0 =
      y 0 * y 1 * y 4 + y 0 * y 2 * y 3 + y 0 * y 3 * y 4 + y 0 * y 4 + y 0 +
        y 1 * y 2 * y 4 + y 1 * y 3 + y 1 * y 4 + y 1 + y 2 * y 3 * y 4 + y 2 * y 3 +
        y 3 * y 4 + y 3 + y 4 := by rfl

@[simp, grind =] lemma ex59Phi_one (y : Fin 5 → ZMod 2) :
    ex59Phi y 1 =
      y 0 * y 1 * y 2 + y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 1 * y 2 * y 4 +
        y 1 * y 3 * y 4 + y 1 * y 3 + y 1 * y 4 + y 2 * y 3 * y 4 + y 2 * y 3 +
        y 2 * y 4 + y 2 + y 3 := by rfl

@[simp, grind =] lemma ex59Phi_two (y : Fin 5 → ZMod 2) :
    ex59Phi y 2 =
      y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 + y 0 * y 2 * y 4 +
        y 0 * y 3 + y 1 * y 2 * y 3 + y 1 * y 3 * y 4 + y 1 * y 3 + y 1 * y 4 +
        y 1 + y 2 + y 3 := by rfl

private def bitVec5 (u : Fin 32) : Fin 5 → ZMod 2 :=
  fun i ↦ if u.1.testBit i.1 then 1 else 0

private def pack5 (y : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨((if y 0 = 1 then 1 else 0) + 2 * (if y 1 = 1 then 1 else 0) +
      4 * (if y 2 = 1 then 1 else 0) + 8 * (if y 3 = 1 then 1 else 0) +
      16 * (if y 4 = 1 then 1 else 0)) % 32, Nat.mod_lt _ (by decide)⟩

private lemma bitVec5_pack5 (y : Fin 5 → ZMod 2) : bitVec5 (pack5 y) = y := by
  decide +revert

private lemma pack5_bitVec5 (u : Fin 32) : pack5 (bitVec5 u) = u := by
  decide +revert

private def bitVec3 (u : Fin 8) : Fin 3 → ZMod 2 :=
  fun i ↦ if u.1.testBit i.1 then 1 else 0

private def pack3 (x : Fin 3 → ZMod 2) : Fin 8 :=
  ⟨((if x 0 = 1 then 1 else 0) + 2 * (if x 1 = 1 then 1 else 0) +
      4 * (if x 2 = 1 then 1 else 0)) % 8, Nat.mod_lt _ (by decide)⟩

private lemma bitVec3_pack3 (x : Fin 3 → ZMod 2) : bitVec3 (pack3 x) = x := by
  decide +revert

/-- The cubic mapping `ex59Phi` $: \mathbb{F}_2^5 \to \mathbb{F}_2^3$ is $4$-to-$1$. -/
theorem isRegularFiber_ex59Phi : IsRegularFiber 4 ex59Phi := by
  rw [isRegularFiber_iff_card_fiberFinset]
  have hcode : ∀ v : Fin 8,
      (Finset.univ.filter (fun u : Fin 32 ↦ ex59Phi (bitVec5 u) = bitVec3 v)).card = 4 := by
    decide
  intro b
  have hcard : (fiberFinset ex59Phi b).card =
      (Finset.univ.filter (fun u : Fin 32 ↦ ex59Phi (bitVec5 u) = b)).card := by
    rw [fiberFinset_def]
    exact Finset.card_bij (fun y _ ↦ pack5 y)
      (fun y hy ↦ by simpa [bitVec5_pack5] using hy)
      (fun y₁ _ y₂ _ h ↦ by rw [← bitVec5_pack5 y₁, ← bitVec5_pack5 y₂, h])
      (fun u hu ↦ ⟨bitVec5 u, by simpa using hu, pack5_bitVec5 u⟩)
  rw [hcard, ← bitVec3_pack3 b]
  exact hcode (pack3 b)

private lemma ex59_nonconst_secondDeriv_aux :
    ∀ a v : Fin 32, a ≠ 0 → v ≠ 0 → v ≠ a →
      ∃ (i : Fin 3) (j : Fin 5),
        secondDeriv (bitVec5 v) (bitVec5 a) ex59Phi (Pi.single j 1) i ≠
          secondDeriv (bitVec5 v) (bitVec5 a) ex59Phi 0 i := by
  decide

/-- For every nonzero $a \in \mathbb{F}_2^5$, the intersection of the constant-derivative
subspaces $L^{(D_a (\mathrm{ex59Phi}_i))}$ over $i \in \mathrm{Fin}\,3$ equals $\{0, a\}$. -/
theorem iInf_constDerivSubspace_ex59Phi (a : Fin 5 → ZMod 2) (ha : a ≠ 0) :
    ((⨅ i : Fin 3, constDerivSubspace (firstDeriv a (fun y ↦ ex59Phi y i)) :
      Submodule (ZMod 2) (Fin 5 → ZMod 2)) : Set (Fin 5 → ZMod 2)) = {0, a} := by
  ext v
  simp only [SetLike.mem_coe, Submodule.mem_iInf, mem_constDerivSubspace_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_contra! hne
    rcases hne with ⟨hv0, hva⟩
    have ha' : pack5 a ≠ 0 := fun h0 ↦
      ha (by rw [← bitVec5_pack5 a, h0]; ext i; fin_cases i <;> rfl)
    have hv' : pack5 v ≠ 0 := fun h0 ↦
      hv0 (by rw [← bitVec5_pack5 v, h0]; ext i; fin_cases i <;> rfl)
    have hva' : pack5 v ≠ pack5 a := fun heq ↦
      hva (by rw [← bitVec5_pack5 v, ← bitVec5_pack5 a, heq])
    obtain ⟨i, j, hij⟩ := ex59_nonconst_secondDeriv_aux (pack5 a) (pack5 v) ha' hv' hva'
    rw [bitVec5_pack5, bitVec5_pack5] at hij
    rcases isConstDerivDir_iff.mp (hv i) with ⟨w₀, hw₀⟩
    have h1 := hw₀ (Pi.single j 1)
    have h2 := hw₀ 0
    rw [← secondDeriv_def, secondDeriv_coord_apply] at h1 h2
    exact hij (h1.trans h2.symm)
  · rintro (rfl | rfl) i
    · exact zero_mem_constDerivSubspace_firstDeriv _ _
    · exact self_mem_constDerivSubspace_firstDeriv _ _

/-- The cubic mapping `ex59Phi` $: \mathbb{F}_2^5 \to \mathbb{F}_2^3$ satisfies property
$(P_1^*)$. -/
theorem hasPropP1Star_ex59Phi : HasPropP1Star ex59Phi :=
  hasPropP1Star_of_iInf_constDerivSubspace_eq_pair iInf_constDerivSubspace_ex59Phi

private lemma ex59_no_linear_structure_aux :
    ∀ (c : Fin 8) (v : Fin 32), c ≠ 0 → v ≠ 0 →
      ∃ u : Fin 32,
        firstDeriv (bitVec5 v) (fun y ↦ dotProduct (bitVec3 c) (ex59Phi y)) (bitVec5 u) ≠
          firstDeriv (bitVec5 v) (fun y ↦ dotProduct (bitVec3 c) (ex59Phi y)) 0 := by
  decide

/-- Every nonzero component function $y \mapsto c \cdot \mathrm{ex59Phi}(y)$
($c \in \mathbb{F}_2^3 \setminus \{0\}$) has no nonzero linear structures. -/
theorem hasNoNonzeroLinearStructures_dotProduct_ex59Phi {c : Fin 3 → ZMod 2} (hc : c ≠ 0) :
    HasNoNonzeroLinearStructures (fun y ↦ dotProduct c (ex59Phi y)) := by
  rw [hasNoNonzeroLinearStructures_iff]
  intro v hv hconst
  have hc' : pack3 c ≠ 0 := fun h0 ↦
    hc (by rw [← bitVec3_pack3 c, h0]; ext i; fin_cases i <;> rfl)
  have hv' : pack5 v ≠ 0 := fun h0 ↦
    hv (by rw [← bitVec5_pack5 v, h0]; ext i; fin_cases i <;> rfl)
  obtain ⟨u, hu⟩ := ex59_no_linear_structure_aux (pack3 c) (pack5 v) hc' hv'
  rw [bitVec3_pack3, bitVec5_pack5] at hu
  rcases isConstDerivDir_iff.mp hconst with ⟨w₀, hw₀⟩
  exact hu ((hw₀ (bitVec5 u)).trans (hw₀ 0).symm)

/-- For all nonzero $a_1 \in \mathbb{F}_2^3$ and nonzero $a_2 \in \mathbb{F}_2^5$, the directional
derivative $y \mapsto a_1 \cdot D_{a_2}\mathrm{ex59Phi}(y)$ does not vanish identically. -/
theorem exists_dotProduct_firstDeriv_ex59Phi_ne_zero
    {a₁ : Fin 3 → ZMod 2} (ha₁ : a₁ ≠ 0) {a₂ : Fin 5 → ZMod 2} (ha₂ : a₂ ≠ 0) :
    ∃ y : Fin 5 → ZMod 2, dotProduct a₁ (firstDeriv a₂ ex59Phi y) ≠ 0 := by
  by_contra! hall
  refine hasNoNonzeroLinearStructures_dotProduct_ex59Phi ha₁ a₂ ha₂ ⟨0, fun y ↦ ?_⟩
  rw [firstDeriv_apply, ← dotProduct_add, ← firstDeriv_apply]
  exact hall y

/-- For every Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$, every $\mathcal{M}$-subspace
of $f(x, y) = x \cdot \mathrm{ex59Phi}(y) + h(y)$ on $\mathbb{F}_2^8$ has dimension at most $3$,
and $\mathbb{F}_2^3 \times \{0_5\}$ is the unique $3$-dimensional $\mathcal{M}$-subspace of
$f$. -/
theorem unique_maximal_mSubspace_almostMMForm_ex59Phi (h : (Fin 5 → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2),
        IsMSubspace (almostMMForm (by decide : 1 ≤ 4) ex59Phi h) V →
          Module.finrank (ZMod 2) V ≤ 3) ∧
      (∀ V : Submodule (ZMod 2) (Fin (2 * 4) → ZMod 2),
        Module.finrank (ZMod 2) V = 3 →
          IsMSubspace (almostMMForm (by decide : 1 ≤ 4) ex59Phi h) V →
            V = canonicalEvenMSubspace 4 1 (by decide)) := by
  rw [almostMMForm_def]
  exact unique_canonicalEvenMSubspace_of_hasPropP1Star_of_dotProduct_firstDeriv_ne_zero
    (m := 4) (k := 1) (by decide) hasPropP1Star_ex59Phi
    (fun _ ha₁ _ ha₂ ↦ exists_dotProduct_firstDeriv_ex59Phi_ne_zero ha₁ ha₂) h

/-- Explicit preimage of $0 \in \mathbb{F}_2^3$ under `ex59Phi`. -/
theorem fiberFinset_ex59Phi_zero :
    fiberFinset ex59Phi 0 =
      {![0, 0, 0, 0, 0], ![1, 0, 0, 1, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 1]} := by
  ext y
  rw [mem_fiberFinset_iff]
  have hmem : ∀ u : Fin 32,
      ex59Phi (bitVec5 u) = 0 ↔
        bitVec5 u ∈
          ({![0, 0, 0, 0, 0], ![1, 0, 0, 1, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 1]} :
            Finset (Fin 5 → ZMod 2)) := by decide
  simpa [bitVec5_pack5] using hmem (pack5 y)

/-- The zero fiber $\{y \in \mathbb{F}_2^5 \mid \mathrm{ex59Phi}(y) = 0\}$ is not a
$2$-dimensional affine subspace of $\mathbb{F}_2^5$. -/
theorem not_isTwoDimAffineFlat_ex59Phi_zero :
    ¬ IsTwoDimAffineFlat {y : Fin 5 → ZMod 2 | ex59Phi y = 0} := by
  rw [← coe_fiberFinset ex59Phi 0, isTwoDimAffineFlat_coe_finset_iff]
  rintro ⟨_, hsum⟩
  rw [fiberFinset_ex59Phi_zero] at hsum
  have h0 : (∑ y ∈ ({![0, 0, 0, 0, 0], ![1, 0, 0, 1, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 1]} :
      Finset (Fin 5 → ZMod 2)), y) 0 = 1 := by decide
  rw [hsum, Pi.zero_apply] at h0
  exact zero_ne_one h0

/-- The fibers of `ex59Phi` do not partition $\mathbb{F}_2^5$ into $2$-dimensional affine
subspaces. -/
theorem not_isTwoFlatPartition_ex59Phi : ¬ IsTwoFlatPartition ex59Phi :=
  fun hpart ↦ not_isTwoDimAffineFlat_ex59Phi_zero (isTwoFlatPartition_iff.mp hpart 0)

/-- For every Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$, the almost
Maiorana–McFarland function $f(x, y) = x \cdot \mathrm{ex59Phi}(y) + h(y)$ on $\mathbb{F}_2^8$ is
not bent. -/
theorem not_isBentZMod2_almostMMForm_ex59Phi (h : (Fin 5 → ZMod 2) → ZMod 2) :
    ¬ IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex59Phi h) := by
  rw [almostMMForm_def]
  intro hbent
  have hw := (isBentZMod2_evenMMForm_iff_regular_and_fiber_walsh (by decide : 1 ≤ 4)).mp hbent
  have hcard : (fiberFinset ex59Phi 0).card = 4 :=
    card_fiberFinset_of_isRegularFiber isRegularFiber_ex59Phi 0
  have hodd : ∀ β : Fin 5 → ZMod 2,
      (∑ y ∈ fiberFinset ex59Phi 0, (h y + dotProduct β y)) = 1 := by
    intro β
    have hβ := hw.2 0 β
    rw [pow_one, sum_zmod2SignInt_eq_card_sub_two_mul, hcard] at hβ
    rw [sum_zmod2_eq_one_iff_odd_card_filter]
    set c := ((fiberFinset ex59Phi 0).filter (fun y ↦ h y + dotProduct β y = 1)).card
    have habs : |(4 : ℤ) - 2 * (c : ℤ)| = 2 := by simpa [c] using hβ
    have hcases : c = 1 ∨ c = 3 := by
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp habs with hpos | hneg <;> omega
    rcases hcases with hc1 | hc3
    · rw [hc1]; exact odd_one
    · rw [hc3]; decide
  have h0 := hodd 0
  simp only [zero_dotProduct, add_zero] at h0
  have he₀ := hodd ![1, 0, 0, 0, 0]
  rw [Finset.sum_add_distrib, h0] at he₀
  have hdot_one :
      (∑ y ∈ fiberFinset ex59Phi 0, dotProduct ![1, 0, 0, 0, 0] y) = 1 := by
    rw [fiberFinset_ex59Phi_zero]; decide
  rw [hdot_one] at he₀
  exact absurd he₀ (by decide)

/-! ### Characterizing Strict $\mathcal{M}$ Membership Inside $\mathcal{GMM}_{m+1}$ -/

private lemma evenBlockEquiv_one_eq_equalBlockEquiv {m : ℕ} (hm : 1 ≤ m)
    (x' : Fin (m - 1) → ZMod 2) (t : ZMod 2) (y : Fin m → ZMod 2) :
    evenBlockEquiv m 1 hm (x', Fin.cons t y) =
      equalBlockEquiv m (finCastLinearEquiv (Nat.sub_add_cancel hm) (Fin.snoc x' t), y) := by
  ext i
  rw [evenBlockEquiv_def, equalBlockEquiv_def, evenBlockEquiv_def]
  simp only [LinearEquiv.trans_apply, finCastLinearEquiv_apply]
  by_cases hi1 : i.1 < m - 1
  · have hL : Fin.cast (by omega : (m - 1) + (m + 1) = 2 * m).symm i =
        Fin.castAdd (m + 1) ⟨i.1, hi1⟩ := by ext; rfl
    have hR : Fin.cast (by omega : (m - 0) + (m + 0) = 2 * m).symm i =
        Fin.castAdd (m + 0) ⟨i.1, by omega⟩ := by ext; rfl
    rw [hL, blockSplitEquiv_castAdd, hR, blockSplitEquiv_castAdd]
    dsimp only
    rw [finCastLinearEquiv_apply]
    have hcs : Fin.cast (Nat.sub_add_cancel hm).symm (⟨i.1, by omega⟩ : Fin (m - 0)) =
        Fin.castSucc ⟨i.1, hi1⟩ := by ext; rfl
    rw [hcs, Fin.snoc_castSucc]
  · by_cases hi2 : i.1 < m
    · have heq : i.1 = m - 1 := by omega
      have hL : Fin.cast (by omega : (m - 1) + (m + 1) = 2 * m).symm i =
          Fin.natAdd (m - 1) 0 := by ext; simp [heq]
      have hR : Fin.cast (by omega : (m - 0) + (m + 0) = 2 * m).symm i =
          Fin.castAdd (m + 0) ⟨i.1, by omega⟩ := by ext; rfl
      rw [hL, blockSplitEquiv_natAdd, hR, blockSplitEquiv_castAdd]
      dsimp only
      rw [Fin.cons_zero, finCastLinearEquiv_apply]
      have hlast : Fin.cast (Nat.sub_add_cancel hm).symm (⟨i.1, by omega⟩ : Fin (m - 0)) =
          Fin.last (m - 1) := by ext; simp [heq]
      rw [hlast, Fin.snoc_last]
    · have hL : Fin.cast (by omega : (m - 1) + (m + 1) = 2 * m).symm i =
          Fin.natAdd (m - 1) (Fin.succ ⟨i.1 - m, by omega⟩) := by ext; simp; omega
      have hR : Fin.cast (by omega : (m - 0) + (m + 0) = 2 * m).symm i =
          Fin.natAdd (m - 0) ⟨i.1 - m, by omega⟩ := by ext; simp; omega
      rw [hL, blockSplitEquiv_natAdd, hR, blockSplitEquiv_natAdd]
      dsimp only
      rw [Fin.cons_succ]

private lemma dotProduct_snoc {p : ℕ} (x u : Fin p → ZMod 2) (t s : ZMod 2) :
    dotProduct (Fin.snoc x t) (Fin.snoc u s) = dotProduct x u + t * s := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma zmod2_cons_linear_decomp {m : ℕ} (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (t : ZMod 2) (y : Fin m → ZMod 2) :
    h (Fin.cons t y) = t * (h (Fin.cons 0 y) + h (Fin.cons 1 y)) + h (Fin.cons 0 y) := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · simp
  · rw [one_mul]
    calc h (Fin.cons 1 y)
        = (h (Fin.cons 0 y) + h (Fin.cons 0 y)) + h (Fin.cons 1 y) := by
          rw [add_self_zmod2, zero_add]
      _ = h (Fin.cons 0 y) + h (Fin.cons 1 y) + h (Fin.cons 0 y) := by abel

private lemma isTwoFlatPartition_and_hasOddFiberWeights_of_snoc_bijective {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hdep : ∀ (t : ZMod 2) (y : Fin m → ZMod 2), φ (Fin.cons t y) = φ (Fin.cons 0 y))
    (hbij : Function.Bijective (fun y : Fin m → ZMod 2 ↦
      (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)) :
        Fin (m - 1 + 1) → ZMod 2))) :
    IsTwoFlatPartition φ ∧ HasOddFiberWeights φ h ∧ IsRegularFiber 4 φ := by
  set ψ : (Fin m → ZMod 2) → (Fin (m - 1 + 1) → ZMod 2) :=
    fun y ↦ Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y))
  have hall : ∀ a : Fin (m - 1) → ZMod 2,
      ((fiberFinset φ a).card = 4 ∧ ∑ y ∈ fiberFinset φ a, y = 0) ∧
        (∑ y ∈ fiberFinset φ a, h y) = 1 := by
    intro a
    obtain ⟨y₀, hy₀⟩ := hbij.2 (Fin.snoc a 0 : Fin (m - 1 + 1) → ZMod 2)
    obtain ⟨y₁, hy₁⟩ := hbij.2 (Fin.snoc a 1 : Fin (m - 1 + 1) → ZMod 2)
    have hy₀₁ : y₀ ≠ y₁ := fun heq ↦ by
      have h01 := congr_fun (hy₀.symm.trans (heq ▸ hy₁)) (Fin.last (m - 1))
      simp at h01
    have hF : fiberFinset φ a =
        {Fin.cons 0 y₀, Fin.cons 1 y₀, Fin.cons 0 y₁, Fin.cons 1 y₁} := by
      ext y'
      rw [mem_fiberFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hφy'
        have hcons : y' = Fin.cons (y' 0) (Fin.tail y') := (Fin.cons_self_tail y').symm
        rw [hcons, hdep (y' 0) (Fin.tail y')] at hφy'
        set s := h (Fin.cons 0 (Fin.tail y')) + h (Fin.cons 1 (Fin.tail y'))
        have hψ_tail : ψ (Fin.tail y') = Fin.snoc a s := by dsimp [ψ]; rw [hφy']
        rcases zmod2_eq_zero_or_one s with hs0 | hs1
        · have htail : Fin.tail y' = y₀ := hbij.1 (by rw [hψ_tail, hs0, hy₀])
          rcases zmod2_eq_zero_or_one (y' 0) with hy0 | hy1
          · left; rw [hcons, hy0, htail]
          · right; left; rw [hcons, hy1, htail]
        · have htail : Fin.tail y' = y₁ := hbij.1 (by rw [hψ_tail, hs1, hy₁])
          rcases zmod2_eq_zero_or_one (y' 0) with hy0 | hy1
          · right; right; left; rw [hcons, hy0, htail]
          · right; right; right; rw [hcons, hy1, htail]
      · have hφ0 : φ (Fin.cons 0 y₀) = a :=
          funext fun i ↦ by simpa [ψ] using congr_fun hy₀ (Fin.castSucc i)
        have hφ1 : φ (Fin.cons 0 y₁) = a :=
          funext fun i ↦ by simpa [ψ] using congr_fun hy₁ (Fin.castSucc i)
        rintro (rfl | rfl | rfl | rfl)
        · exact hφ0
        · rw [hdep 1 y₀, hφ0]
        · exact hφ1
        · rw [hdep 1 y₁, hφ1]
    have hnot1 : Fin.cons (0 : ZMod 2) y₀ ∉
        ({Fin.cons 1 y₀, Fin.cons 0 y₁, Fin.cons 1 y₁} : Finset (Fin (m + 1) → ZMod 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have h0 := congr_fun h 0; simp at h0,
        fun h ↦ hy₀₁ (funext fun j ↦ by simpa using congr_fun h (Fin.succ j)),
        fun h ↦ by have h0 := congr_fun h 0; simp at h0⟩
    have hnot2 : Fin.cons (1 : ZMod 2) y₀ ∉
        ({Fin.cons 0 y₁, Fin.cons 1 y₁} : Finset (Fin (m + 1) → ZMod 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have h0 := congr_fun h 0; simp at h0,
        fun h ↦ hy₀₁ (funext fun j ↦ by simpa using congr_fun h (Fin.succ j))⟩
    have hne3 : (Fin.cons (0 : ZMod 2) y₁ : Fin (m + 1) → ZMod 2) ≠ Fin.cons 1 y₁ :=
      fun h ↦ by have h0 := congr_fun h 0; simp at h0
    rw [hF]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_pair hne3]
    · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_pair hne3]
      ext k
      refine Fin.cases (by simp [add_self_zmod2]) (fun j ↦ ?_) k
      simp only [Pi.add_apply, Fin.cons_succ, Pi.zero_apply]
      calc y₀ j + (y₀ j + (y₁ j + y₁ j)) = (y₀ j + y₀ j) + (y₁ j + y₁ j) := by abel
        _ = 0 := by rw [add_self_zmod2, add_self_zmod2, add_zero]
    · rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_pair hne3]
      have hs₀ : h (Fin.cons 0 y₀) + h (Fin.cons 1 y₀) = 0 := by
        simpa [ψ] using congr_fun hy₀ (Fin.last (m - 1))
      have hs₁ : h (Fin.cons 0 y₁) + h (Fin.cons 1 y₁) = 1 := by
        simpa [ψ] using congr_fun hy₁ (Fin.last (m - 1))
      calc h (Fin.cons 0 y₀) + (h (Fin.cons 1 y₀) + (h (Fin.cons 0 y₁) + h (Fin.cons 1 y₁)))
          = (h (Fin.cons 0 y₀) + h (Fin.cons 1 y₀)) +
              (h (Fin.cons 0 y₁) + h (Fin.cons 1 y₁)) := by abel
        _ = 1 := by rw [hs₀, hs₁, zero_add]
  have hpart : IsTwoFlatPartition φ :=
    isTwoFlatPartition_iff_card_four_and_sum_zero.mpr fun a ↦ (hall a).1
  have hodd : HasOddFiberWeights φ h :=
    hasOddFiberWeights_iff_sum_eq_one.mpr fun a ↦ (hall a).2
  exact ⟨hpart, hodd, isRegularFiber_four_of_isTwoFlatPartition hpart⟩

/-- Complete characterization of when an almost Maiorana–McFarland function
$f(x', y') = x' \cdot \phi(y') + h(y')$ ($1 \le m$) belongs to the strict Maiorana–McFarland class
$\mathcal{M}$: $f \in \mathcal{M}$ if and only if $\phi$ is $4$-to-$1$, $\phi(t, y) = \phi(0, y)$
depends only on the last $m$ variables, $h'(y) := h(0, y) + h(1, y)$ is balanced on
$\mathbb{F}_2^m$, and $y \mapsto (\phi(0, y), h'(y))$ is a bijection. -/
theorem almostMMForm_mem_mmClass_iff {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    almostMMForm hm φ h ∈ mmClass m ↔
      IsRegularFiber 4 φ ∧
        (∀ (t : ZMod 2) (y : Fin m → ZMod 2), φ (Fin.cons t y) = φ (Fin.cons 0 y)) ∧
        IsBalancedZMod2 (fun y : Fin m → ZMod 2 ↦ h (Fin.cons 0 y) + h (Fin.cons 1 y)) ∧
        Function.Bijective (fun y : Fin m → ZMod 2 ↦
          (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)) :
            Fin (m - 1 + 1) → ZMod 2)) := by
  let eCast := finCastLinearEquiv (Nat.sub_add_cancel hm)
  constructor
  · intro hmem
    rcases mem_mmClass_iff.mp hmem with ⟨π, g, hπ, heq⟩
    let π' : (Fin m → ZMod 2) → (Fin (m - 1) → ZMod 2) :=
      fun y i ↦ (eCast.symm (π y)) (Fin.castSucc i)
    let πLast : (Fin m → ZMod 2) → ZMod 2 :=
      fun y ↦ (eCast.symm (π y)) (Fin.last (m - 1))
    have hsnoc_π : ∀ y : Fin m → ZMod 2, Fin.snoc (π' y) (πLast y) = eCast.symm (π y) := by
      intro y; ext k
      exact Fin.lastCases (by simp [πLast]) (fun i ↦ by simp [π']) k
    have hval : ∀ (x' : Fin (m - 1) → ZMod 2) (t : ZMod 2) (y : Fin m → ZMod 2),
        dotProduct x' (φ (Fin.cons t y)) + h (Fin.cons t y) =
          dotProduct x' (π' y) + t * πLast y + g y := by
      intro x' t y
      have hpt := congr_fun heq (evenBlockEquiv m 1 hm (x', Fin.cons t y))
      rw [almostMMForm_evenBlockEquiv, evenBlockEquiv_one_eq_equalBlockEquiv hm,
        equalMMForm_equalBlockEquiv] at hpt
      have hdot : dotProduct (eCast (Fin.snoc x' t)) (π y) =
          dotProduct x' (π' y) + t * πLast y := by
        calc dotProduct (eCast (Fin.snoc x' t)) (π y)
            = dotProduct (eCast (Fin.snoc x' t)) (eCast (eCast.symm (π y))) := by simp
          _ = dotProduct (Fin.snoc x' t) (Fin.snoc (π' y) (πLast y)) := by
              rw [dotProduct_finCastLinearEquiv, hsnoc_π]
          _ = dotProduct x' (π' y) + t * πLast y := dotProduct_snoc _ _ _ _
      rwa [hdot] at hpt
    have hh_val : ∀ (t : ZMod 2) (y : Fin m → ZMod 2),
        h (Fin.cons t y) = t * πLast y + g y := fun t y ↦ by simpa using hval 0 t y
    have hderiv_eq : ∀ y : Fin m → ZMod 2,
        h (Fin.cons 0 y) + h (Fin.cons 1 y) = πLast y := fun y ↦ by
      rw [hh_val 0 y, hh_val 1 y, zero_mul, zero_add, one_mul]
      calc g y + (πLast y + g y) = πLast y + (g y + g y) := by abel
        _ = πLast y := by rw [add_self_zmod2, add_zero]
    have hφ_eq : ∀ (t : ZMod 2) (y : Fin m → ZMod 2), φ (Fin.cons t y) = π' y := by
      intro t y; ext i
      have hi := hval (Pi.single i 1) t y
      rw [hh_val t y, ← add_assoc] at hi
      simpa using add_right_cancel hi
    have hdep : ∀ (t : ZMod 2) (y : Fin m → ZMod 2),
        φ (Fin.cons t y) = φ (Fin.cons 0 y) := fun t y ↦ by rw [hφ_eq t y, hφ_eq 0 y]
    have hbij : Function.Bijective (fun y : Fin m → ZMod 2 ↦
        (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)) :
          Fin (m - 1 + 1) → ZMod 2)) := by
      have hfun : (fun y : Fin m → ZMod 2 ↦
          (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)) :
            Fin (m - 1 + 1) → ZMod 2)) = fun y ↦ eCast.symm (π y) := by
        ext y k; rw [hφ_eq 0 y, hderiv_eq y, hsnoc_π y]
      rw [hfun]
      exact eCast.symm.bijective.comp hπ
    have hbal : IsBalancedZMod2 (fun y : Fin m → ZMod 2 ↦
        h (Fin.cons 0 y) + h (Fin.cons 1 y)) := by
      let c : Fin (m - 1 + 1) → ZMod 2 := Pi.single (Fin.last (m - 1)) 1
      have hc : c ≠ 0 := fun h0 ↦ by simpa [c] using congr_fun h0 (Fin.last (m - 1))
      have hec : eCast c ≠ 0 := fun h0 ↦ hc (eCast.injective (by simpa using h0))
      have heq_fn : (fun y : Fin m → ZMod 2 ↦ h (Fin.cons 0 y) + h (Fin.cons 1 y)) =
          fun y ↦ dotProduct (eCast c) (π y) := by
        ext y
        calc h (Fin.cons 0 y) + h (Fin.cons 1 y)
            = dotProduct c (eCast.symm (π y)) := by rw [hderiv_eq y]; simp [c, πLast]
          _ = dotProduct (eCast c) (eCast (eCast.symm (π y))) :=
              (dotProduct_finCastLinearEquiv _ _ _).symm
          _ = dotProduct (eCast c) (π y) := by simp
      rw [heq_fn]
      exact isBalancedZMod2_dotProduct_of_bijective hπ hec
    have hreg := (isTwoFlatPartition_and_hasOddFiberWeights_of_snoc_bijective hdep hbij).2.2
    exact ⟨hreg, hdep, hbal, hbij⟩
  · rintro ⟨_, hdep, _, hbij⟩
    let π : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
      fun y ↦ eCast (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)))
    let g : (Fin m → ZMod 2) → ZMod 2 := fun y ↦ h (Fin.cons 0 y)
    rw [mem_mmClass_iff]
    refine ⟨π, g, eCast.bijective.comp hbij, ?_⟩
    ext z
    obtain ⟨⟨x', y'⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective z
    have hy' : y' = Fin.cons (y' 0) (Fin.tail y') := (Fin.cons_self_tail y').symm
    rw [hy', almostMMForm_evenBlockEquiv, evenBlockEquiv_one_eq_equalBlockEquiv hm,
      equalMMForm_equalBlockEquiv]
    have hdot : dotProduct (eCast (Fin.snoc x' (y' 0))) (π (Fin.tail y')) =
        dotProduct x' (φ (Fin.cons 0 (Fin.tail y'))) +
          y' 0 * (h (Fin.cons 0 (Fin.tail y')) + h (Fin.cons 1 (Fin.tail y'))) := by
      dsimp [π]
      rw [dotProduct_finCastLinearEquiv, dotProduct_snoc]
    rw [hdot, hdep (y' 0) (Fin.tail y'), zmod2_cons_linear_decomp h (y' 0) (Fin.tail y')]
    dsimp [g]
    abel

/-- Every almost Maiorana–McFarland function $f(x', y') = x' \cdot \phi(y') + h(y')$ belonging to
$\mathcal{M}$ automatically satisfies the $2$-flat fiber partition condition, odd fiber weights,
and bentness. -/
theorem isTwoFlatPartition_and_hasOddFiberWeights_of_almostMMForm_mem_mmClass {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hmem : almostMMForm hm φ h ∈ mmClass m) :
    IsTwoFlatPartition φ ∧ HasOddFiberWeights φ h ∧ IsBentZMod2 (almostMMForm hm φ h) := by
  rcases (almostMMForm_mem_mmClass_iff hm φ h).mp hmem with ⟨_, hdep, _, hbij⟩
  rcases isTwoFlatPartition_and_hasOddFiberWeights_of_snoc_bijective hdep hbij with
    ⟨hpart, hodd, _⟩
  exact ⟨hpart, hodd, isBentZMod2_of_mem_mmClass hmem⟩

/-- Existential characterization of strict Maiorana–McFarland membership via almost
Maiorana–McFarland representations ($1 \le m$). -/
theorem mem_mmClass_iff_exists_almostMMForm {m : ℕ} (hm : 1 ≤ m)
    (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    f ∈ mmClass m ↔
      ∃ (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
        (h : (Fin (m + 1) → ZMod 2) → ZMod 2),
        f = almostMMForm hm φ h ∧
          IsTwoFlatPartition φ ∧
          HasOddFiberWeights φ h ∧
          IsRegularFiber 4 φ ∧
          (∀ (t : ZMod 2) (y : Fin m → ZMod 2), φ (Fin.cons t y) = φ (Fin.cons 0 y)) ∧
          IsBalancedZMod2 (fun y : Fin m → ZMod 2 ↦ h (Fin.cons 0 y) + h (Fin.cons 1 y)) ∧
          Function.Bijective (fun y : Fin m → ZMod 2 ↦
            (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)) :
              Fin (m - 1 + 1) → ZMod 2)) := by
  constructor
  · intro hf
    have hgmm : f ∈ gmmClass m 1 :=
      gmmClass_mono (Nat.zero_le 1) hm (mmClass_subset_gmmClass_zero m hf)
    obtain ⟨φ, h, rfl⟩ := (mem_gmmClass_iff hm).mp hgmm
    rw [← almostMMForm_def] at hf ⊢
    rcases isTwoFlatPartition_and_hasOddFiberWeights_of_almostMMForm_mem_mmClass hm hf with
      ⟨hpart, hodd, _⟩
    rcases (almostMMForm_mem_mmClass_iff hm φ h).mp hf with ⟨hreg, hdep, hbal, hbij⟩
    exact ⟨φ, h, rfl, hpart, hodd, hreg, hdep, hbal, hbij⟩
  · rintro ⟨φ, h, rfl, _, _, hreg, hdep, hbal, hbij⟩
    exact (almostMMForm_mem_mmClass_iff hm φ h).mpr ⟨hreg, hdep, hbal, hbij⟩

/-- Universal characterization of strict Maiorana–McFarland membership for any function
$f \in \mathcal{GMM}_{m+1}$ ($1 \le m$). -/
theorem mem_mmClass_iff_forall_almostMMForm_of_mem_gmmClass {m : ℕ} (hm : 1 ≤ m)
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} (hf : f ∈ gmmClass m 1) :
    f ∈ mmClass m ↔
      ∀ (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
        (h : (Fin (m + 1) → ZMod 2) → ZMod 2),
        f = almostMMForm hm φ h →
          IsRegularFiber 4 φ ∧
            (∀ (t : ZMod 2) (y : Fin m → ZMod 2), φ (Fin.cons t y) = φ (Fin.cons 0 y)) ∧
            IsBalancedZMod2 (fun y : Fin m → ZMod 2 ↦ h (Fin.cons 0 y) + h (Fin.cons 1 y)) ∧
            Function.Bijective (fun y : Fin m → ZMod 2 ↦
              (Fin.snoc (φ (Fin.cons 0 y)) (h (Fin.cons 0 y) + h (Fin.cons 1 y)) :
                Fin (m - 1 + 1) → ZMod 2)) := by
  constructor
  · rintro hmem φ h rfl
    exact (almostMMForm_mem_mmClass_iff hm φ h).mp hmem
  · intro hall
    obtain ⟨φ, h, rfl⟩ := (mem_gmmClass_iff hm).mp hf
    rw [← almostMMForm_def]
    exact (almostMMForm_mem_mmClass_iff hm φ h).mpr (hall φ h (almostMMForm_def hm φ h).symm)

/-! ### Explicit $8$-Variable Member of $\mathcal{GMM}_5 \cap \mathcal{M}$ -/

/-- Explicit $4$-to-$1$ mapping $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ independent of its
first coordinate $y_0$. -/
def ex511Phi (y : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 1 * y 2 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4,
    y 2 + y 3 + y 4 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4,
    y 1 + y 2 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3 + y 4 + y 3 * y 4 +
      y 1 * y 3 * y 4 + y 2 * y 3 * y 4]

lemma ex511Phi_def :
    ex511Phi = fun y ↦
      ![y 1 * y 2 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4,
        y 2 + y 3 + y 4 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4,
        y 1 + y 2 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3 + y 4 + y 3 * y 4 +
          y 1 * y 3 * y 4 + y 2 * y 3 * y 4] := by rfl

@[simp, grind =] lemma ex511Phi_zero (y : Fin 5 → ZMod 2) :
    ex511Phi y 0 =
      y 1 * y 2 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4 := by rfl

@[simp, grind =] lemma ex511Phi_one (y : Fin 5 → ZMod 2) :
    ex511Phi y 1 = y 2 + y 3 + y 4 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4 := by rfl

@[simp, grind =] lemma ex511Phi_two (y : Fin 5 → ZMod 2) :
    ex511Phi y 2 =
      y 1 + y 2 + y 1 * y 2 + y 1 * y 3 + y 2 * y 3 + y 4 + y 3 * y 4 +
        y 1 * y 3 * y 4 + y 2 * y 3 * y 4 := by rfl

/-- Explicit $5$-variable Boolean residual function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$ pairing
with `ex511Phi` to form an $8$-variable bent function in $\mathcal{GMM}_5 \cap \mathcal{M}$. -/
def ex511H (y : Fin 5 → ZMod 2) : ZMod 2 :=
  y 0 + y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 4 +
    y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 1 * y 3 * y 4 +
    y 0 * y 2 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4

lemma ex511H_def :
    ex511H = fun y ↦
      y 0 + y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 4 +
        y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 1 * y 3 * y 4 +
        y 0 * y 2 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4 := by rfl

@[simp, grind =] lemma ex511H_apply (y : Fin 5 → ZMod 2) :
    ex511H y =
      y 0 + y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 4 +
        y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 1 * y 3 * y 4 +
        y 0 * y 2 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4 := by rfl

/-- Factored $4$-variable permutation $\pi : \mathbb{F}_2^4 \to \mathbb{F}_2^4$ extending
`ex511Phi` by $y \mapsto \mathrm{ex511H}(0, y) + \mathrm{ex511H}(1, y)$. -/
def ex511Pi (y : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![y 0 * y 1 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3,
    y 1 + y 2 + y 3 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3,
    y 0 + y 1 + y 0 * y 1 + y 0 * y 2 + y 1 * y 2 + y 3 + y 2 * y 3 +
      y 0 * y 2 * y 3 + y 1 * y 2 * y 3,
    1 + y 0 + y 1 + y 2 + y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 +
      y 1 * y 2 * y 3]

lemma ex511Pi_def :
    ex511Pi = fun y ↦
      ![y 0 * y 1 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3,
        y 1 + y 2 + y 3 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3,
        y 0 + y 1 + y 0 * y 1 + y 0 * y 2 + y 1 * y 2 + y 3 + y 2 * y 3 +
          y 0 * y 2 * y 3 + y 1 * y 2 * y 3,
        1 + y 0 + y 1 + y 2 + y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 +
          y 1 * y 2 * y 3] := by rfl

/-- Factored $4$-variable residual function $g(y) = \mathrm{ex511H}(0, y)$ on $\mathbb{F}_2^4$. -/
def ex511G (y : Fin 4 → ZMod 2) : ZMod 2 :=
  y 1 * y 2 + y 0 * y 3 + y 0 * y 2 * y 3 + y 0 * y 1 * y 2 * y 3

lemma ex511G_def :
    ex511G = fun y ↦ y 1 * y 2 + y 0 * y 3 + y 0 * y 2 * y 3 + y 0 * y 1 * y 2 * y 3 := by rfl

@[simp, grind =] lemma ex511G_apply (y : Fin 4 → ZMod 2) :
    ex511G y = y 1 * y 2 + y 0 * y 3 + y 0 * y 2 * y 3 + y 0 * y 1 * y 2 * y 3 := by rfl

/-- The mapping `ex511Phi` is independent of its first coordinate. -/
theorem ex511Phi_cons_eq (t : ZMod 2) (y : Fin 4 → ZMod 2) :
    ex511Phi (Fin.cons t y) = ex511Phi (Fin.cons 0 y) := by
  ext i; fin_cases i <;> rfl

/-- `ex511Pi` coincides with $y \mapsto (\mathrm{ex511Phi}(0, y),
\mathrm{ex511H}(0, y) + \mathrm{ex511H}(1, y))$. -/
theorem ex511Pi_eq_snoc (y : Fin 4 → ZMod 2) :
    ex511Pi y =
      Fin.snoc (ex511Phi (Fin.cons 0 y)) (ex511H (Fin.cons 0 y) + ex511H (Fin.cons 1 y)) := by
  decide +revert

/-- `ex511G` coincides with $y \mapsto \mathrm{ex511H}(0, y)$. -/
theorem ex511G_eq_cons_zero (y : Fin 4 → ZMod 2) :
    ex511G y = ex511H (Fin.cons 0 y) := by
  decide +revert

/-- `ex511Pi` is a permutation of $\mathbb{F}_2^4$. -/
theorem bijective_ex511Pi : Function.Bijective ex511Pi := by
  decide

/-- The directional derivative $y \mapsto \mathrm{ex511H}(0, y) + \mathrm{ex511H}(1, y)$ is
balanced on $\mathbb{F}_2^4$. -/
theorem isBalancedZMod2_ex511_deriv :
    IsBalancedZMod2 (fun y : Fin 4 → ZMod 2 ↦ ex511H (Fin.cons 0 y) + ex511H (Fin.cons 1 y)) := by
  have heq : (fun y : Fin 4 → ZMod 2 ↦ ex511H (Fin.cons 0 y) + ex511H (Fin.cons 1 y)) =
      fun y ↦ dotProduct ![0, 0, 0, 1] (ex511Pi y) := by
    ext y; revert y; decide
  rw [heq]
  exact isBalancedZMod2_dotProduct_of_bijective bijective_ex511Pi (by decide)

/-- Identity between the $\mathcal{GMM}_5$ form built from `ex511Phi`, `ex511H` and the factored
strict Maiorana–McFarland form built from `ex511Pi`, `ex511G`. -/
theorem almostMMForm_ex511_eq_equalMMForm :
    almostMMForm (by decide : 1 ≤ 4) ex511Phi ex511H = equalMMForm ex511Pi ex511G := by
  ext z
  obtain ⟨⟨x', y'⟩, rfl⟩ := (evenBlockEquiv 4 1 (by decide)).surjective z
  have hy' : y' = Fin.cons (y' 0) (Fin.tail y') := (Fin.cons_self_tail y').symm
  rw [hy', almostMMForm_evenBlockEquiv, evenBlockEquiv_one_eq_equalBlockEquiv (by decide),
    equalMMForm_equalBlockEquiv]
  have hcast : finCastLinearEquiv (Nat.sub_add_cancel (by decide : 1 ≤ 4))
      (Fin.snoc x' (y' 0)) = Fin.snoc x' (y' 0) := by ext; rfl
  rw [hcast, ex511Pi_eq_snoc, dotProduct_snoc, ex511Phi_cons_eq (y' 0), ex511G_eq_cons_zero,
    zmod2_cons_linear_decomp ex511H (y' 0) (Fin.tail y')]
  abel

/-- The $8$-variable function `almostMMForm _ ex511Phi ex511H` belongs to the strict
Maiorana–McFarland class $\mathcal{M}$. -/
theorem almostMMForm_ex511_mem_mmClass :
    almostMMForm (by decide : 1 ≤ 4) ex511Phi ex511H ∈ mmClass 4 := by
  rw [almostMMForm_ex511_eq_equalMMForm]
  exact equalMMForm_mem_mmClass bijective_ex511Pi ex511G

/-- The $8$-variable function `almostMMForm _ ex511Phi ex511H` is bent. -/
theorem isBentZMod2_almostMMForm_ex511 :
    IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex511Phi ex511H) :=
  isBentZMod2_of_mem_mmClass almostMMForm_ex511_mem_mmClass

/-! ### Disguised Variable Independence and Completed Class $\mathcal{M}^\#$ Membership -/

/-- If $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($1 \le m$) is independent of its first
coordinate, then for any affine equivalences $y \mapsto A(y) + a_0$ of $\mathbb{F}_2^{m-1}$ and
$y' \mapsto B(y') + b_0$ of $\mathbb{F}_2^{m+1}$, every bent function of the form
$f(x', y') = x' \cdot (A(\phi(B(y') + b_0)) + a_0) + h'(y')$ belongs to the completed
Maiorana–McFarland class $\mathcal{M}^\#$. -/
theorem almostMMForm_affineEquiv_mem_mmCompletedClass_of_isBentZMod2 {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (hdep : ∀ (t : ZMod 2) (y : Fin m → ZMod 2), φ (Fin.cons t y) = φ (Fin.cons 0 y))
    (A : (Fin (m - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m - 1) → ZMod 2))
    (a₀ : Fin (m - 1) → ZMod 2)
    (B : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2))
    (b₀ : Fin (m + 1) → ZMod 2)
    {h' : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) h')) :
    almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) h' ∈ mmCompletedClass m := by
  set φ' : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2) := fun y' ↦ A (φ (B y' + b₀)) + a₀
  let e₀ : Fin (m + 1) → ZMod 2 := Pi.single 0 1
  let v : Fin (m + 1) → ZMod 2 := B.symm e₀
  have hv0 : v ≠ 0 := by
    intro h0
    have hp : e₀ 0 = 0 := congr_fun (B.symm.injective (h0.trans (map_zero B.symm).symm)) 0
    simp [e₀] at hp
  have hfirst_v : firstDeriv v φ' = 0 := by
    ext y' i
    rw [firstDeriv_apply, Pi.zero_apply]
    have hBv : B (y' + v) + b₀ = (B y' + b₀) + e₀ := by
      dsimp [v]; rw [map_add, LinearEquiv.apply_symm_apply]; abel
    set u := B y' + b₀
    have hu1 : u + e₀ = Fin.cons (u 0 + 1) (Fin.tail u) := by
      ext k; exact Fin.cases (by simp [e₀]) (fun j ↦ by simp [e₀, Fin.tail]) k
    have hu0 : u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
    have hφ_eq : φ (B (y' + v) + b₀) = φ u := by
      rw [hBv, hu1, hdep (u 0 + 1) (Fin.tail u), ← hdep (u 0) (Fin.tail u), ← hu0]
    dsimp [φ']
    rw [hφ_eq, add_self_zmod2]
  let S : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2) := Submodule.span (ZMod 2) {v}
  let W : Submodule (ZMod 2) ((Fin (m - 1) → ZMod 2) × (Fin (m + 1) → ZMod 2)) :=
    Submodule.prod ⊤ S
  let U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) := W.map (evenBlockEquiv m 1 hm).toLinearMap
  have hU_dim : Module.finrank (ZMod 2) U = m := by
    rw [LinearEquiv.finrank_map_eq]
    let eProd : W ≃ₗ[ZMod 2] ((Fin (m - 1) → ZMod 2) × S) :=
      { toFun := fun w ↦ (w.1.1, ⟨w.1.2, w.2.2⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun xs ↦ ⟨(xs.1, xs.2.1), ⟨trivial, xs.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eProd.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, finrank_span_singleton hv0]
    omega
  have hmem_S : ∀ z ∈ S, z = 0 ∨ z = v := fun z hz ↦ by
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  have hU_M : IsMSubspace (almostMMForm hm φ' h') U := by
    rw [isMSubspace_iff_apply]
    intro a ha b hb z
    rcases Submodule.mem_map.mp ha with ⟨⟨a₁, a₂⟩, ⟨_, ha₂⟩, rfl⟩
    rcases Submodule.mem_map.mp hb with ⟨⟨b₁, b₂⟩, ⟨_, hb₂⟩, rfl⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective z
    change secondDeriv (evenBlockEquiv m 1 hm (a₁, a₂)) (evenBlockEquiv m 1 hm (b₁, b₂))
      (almostMMForm hm φ' h') (evenBlockEquiv m 1 hm (x, y)) = 0
    rw [secondDeriv_almostMMForm]
    rcases hmem_S a₂ ha₂ with rfl | rfl <;> rcases hmem_S b₂ hb₂ with rfl | rfl
    · simp
    · simp [hfirst_v]
    · simp [hfirst_v]
    · have hsd_φ' : secondDeriv v v φ' y = 0 := by rw [secondDeriv_self, Pi.zero_apply]
      have hsd_h' : secondDeriv v v h' y = 0 := by rw [secondDeriv_self, Pi.zero_apply]
      simp [hsd_φ', hsd_h', hfirst_v]
  exact (dillon_mem_mmCompletedClass_iff hbent).mpr ⟨U, hU_dim, hU_M⟩

/-- Extended affine equivalence between $f_0(x', y') = x' \cdot \phi(y') + h_0(y')$ and
$f(x', y') = x' \cdot (A(\phi(B(y') + b_0)) + a_0) + h_0(B(y') + b_0)$ ($1 \le m$). -/
theorem isEAEquivalent_almostMMForm_affineEquiv {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h₀ : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (A : (Fin (m - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m - 1) → ZMod 2))
    (a₀ : Fin (m - 1) → ZMod 2)
    (B : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2))
    (b₀ : Fin (m + 1) → ZMod 2) :
    IsEAEquivalent (almostMMForm hm φ h₀)
      (almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) (fun y' ↦ h₀ (B y' + b₀))) := by
  let e := evenBlockEquiv m 1 hm
  let E : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
    e.symm.trans ((LinearEquiv.prodCongr (dotProductAdjoint A) B).trans e)
  rw [isEAEquivalent_iff]
  refine ⟨E, e (0, b₀), e (a₀, 0), 0, fun z ↦ ?_⟩
  obtain ⟨⟨x', y'⟩, rfl⟩ := e.surjective z
  have hEz : E (e (x', y')) + e (0, b₀) = e (dotProductAdjoint A x', B y' + b₀) := by
    dsimp [E]
    rw [← map_add]
    congr 1
    simp
  have hdot_c : dotProduct (e (a₀, 0)) (e (x', y')) = dotProduct x' a₀ := by
    rw [dotProduct_evenBlockEquiv, zero_dotProduct, add_zero, dotProduct_comm]
  rw [hEz, hdot_c, add_zero, almostMMForm_evenBlockEquiv, almostMMForm_evenBlockEquiv,
    dotProduct_add, dotProduct_comm x' (A (φ (B y' + b₀))),
    dotProduct_apply_eq_dotProduct_dotProductAdjoint A (φ (B y' + b₀)) x',
    dotProduct_comm (φ (B y' + b₀)) (dotProductAdjoint A x')]
  abel

/-- Any mapping $\phi'(y') = A(\phi(B(y') + b_0)) + a_0$ affine equivalent to a mapping $\phi$
arising from a strict Maiorana–McFarland function in $\mathcal{GMM}_{m+1} \cap \mathcal{M}$ admits
a bent completion $f(x', y') = x' \cdot \phi'(y') + h_0(B(y') + b_0)$ in $\mathcal{M}^\#$, and in
fact every bent function $f(x', y') = x' \cdot \phi'(y') + h'(y')$ belongs to $\mathcal{M}^\#$. -/
theorem exists_bent_and_forall_mem_mmCompletedClass_of_affineEquiv {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h₀ : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hmem : almostMMForm hm φ h₀ ∈ mmClass m)
    (A : (Fin (m - 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m - 1) → ZMod 2))
    (a₀ : Fin (m - 1) → ZMod 2)
    (B : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 1) → ZMod 2))
    (b₀ : Fin (m + 1) → ZMod 2) :
    (IsBentZMod2 (almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) (fun y' ↦ h₀ (B y' + b₀))) ∧
        almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) (fun y' ↦ h₀ (B y' + b₀)) ∈
          mmCompletedClass m) ∧
      ∀ h' : (Fin (m + 1) → ZMod 2) → ZMod 2,
        IsBentZMod2 (almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) h') →
          almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) h' ∈ mmCompletedClass m := by
  have hea := isEAEquivalent_almostMMForm_affineEquiv hm φ h₀ A a₀ B b₀
  have hbent₀ : IsBentZMod2 (almostMMForm hm φ h₀) := isBentZMod2_of_mem_mmClass hmem
  have hbent' : IsBentZMod2
      (almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) (fun y' ↦ h₀ (B y' + b₀))) :=
    hea.isBentZMod2_iff.mp hbent₀
  have hcomp' : almostMMForm hm (fun y' ↦ A (φ (B y' + b₀)) + a₀) (fun y' ↦ h₀ (B y' + b₀)) ∈
      mmCompletedClass m :=
    mem_mmCompletedClass_iff_exists_isEAEquivalent.mpr ⟨almostMMForm hm φ h₀, hmem, hea⟩
  rcases (almostMMForm_mem_mmClass_iff hm φ h₀).mp hmem with ⟨_, hdep, _, _⟩
  exact ⟨⟨hbent', hcomp'⟩, fun _ hh' ↦
    almostMMForm_affineEquiv_mem_mmCompletedClass_of_isBentZMod2 hm hdep A a₀ B b₀ hh'⟩

end Papers.arxiv_2508_14265
