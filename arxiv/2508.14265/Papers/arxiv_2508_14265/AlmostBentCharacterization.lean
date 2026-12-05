module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265v1, https://arxiv.org/abs/2508.14265v1, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14265.Defs
public import Mathlib.Order.PiLex

/-!
# Bentness, Dual Form, and Counting in the Almost Maiorana–McFarland Class

This module formalizes Subsection 3.1 of Kudin,
Pasalic, Polujan, Zhang, and Zhao, *"Almost Maiorana-McFarland bent functions"*
(`arXiv:2508.14265v1`), under standard Lean axioms:

1. **Affine $2$-flat fiber and odd-weight characterization of bentness**: a Boolean function
   $f(x, y) = x \cdot \phi(y) + h(y)$ in $\mathcal{GMM}_{m+1}$ ($m \ge 1$) is bent if and only if
   the fibers $\{\phi^{-1}(a) \mid a \in \mathbb{F}_2^{m-1}\}$ partition $\mathbb{F}_2^{m+1}$ into
   $2$-dimensional affine subspaces and every fiber restriction $h|_{\phi^{-1}(a)}$ has odd
   Hamming weight ($1$ or $3$).
2. **Permutation extension of $4$-to-$1$ mappings**: every $4$-to-$1$ mapping
   $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ (and hence every $2$-flat partition map)
   extends by two coordinate functions $\psi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^2$ to a
   permutation of $\mathbb{F}_2^{m+1}$.
3. **Hamming weight formula and sharp bounds for $h$**: when $f$ is bent,
   $\mathrm{wt}(h) = 2^{m-1} + 2 |N_3|$ for
   $N_3 = \{a \mid \mathrm{wt}(h|_{\phi^{-1}(a)}) = 3\}$, yielding
   $2^{m-1} \le \mathrm{wt}(h) \le 3 \cdot 2^{m-1}$.
4. **Explicit dual bent function and order-independence**: for any strict total order $\prec$ on
   $\mathbb{F}_2^{m+1}$ (and in particular the lexicographic order `zmod2LexLT`), the dual bent
   function satisfies
   $f^*(a, b) = \sum_{y \prec y' \in \phi^{-1}(a)} (h(y) + b \cdot y)(h(y') + b \cdot y')$,
   together with the $256$ odd-weight selector representations on $\mathbb{F}_2^4$ and their
   evaluation invariance on bent fibers.
5. **Exact counting and five-valued Walsh spectrum**: for a fixed $2$-flat partition $\phi$, there
   are $2^{3 \cdot 2^{m-1}}$ Boolean functions $h : \mathbb{F}_2^{m+1} \to \mathbb{F}_2$ making
   $f(x, y) = x \cdot \phi(y) + h(y)$ bent, while for any $4$-to-$1$ map $\phi$ and arbitrary $h$,
   every Walsh–Hadamard coefficient belongs to $\{0, \pm 2^m, \pm 2^{m+1}\}$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2508_14265`:

- `isBentZMod2_almostMMForm_iff`,
  `fiberWeight_eq_one_or_three_of_isTwoFlatPartition_of_hasOddFiberWeights`.
- `exists_bijective_extension_of_isRegularFiber_four`,
  `exists_bijective_extension_of_isTwoFlatPartition`.
- `hammingNorm_eq_two_pow_add_two_mul_card_weight_three`,
  `hammingNorm_bounds_of_isBentZMod2_almostMMForm`.
- `quadOddSelector`, `strictPairSum`, `strictPairSum_congr_order`,
  `strictPairSum_eq_quadOddSelector`, `zmod2LexLT`, `instIsStrictTotalOrderZMod2LexLT`,
  `bentDualZMod2_almostMMForm`, `bentDualZMod2_almostMMForm_lex`.
- `IsOddWeightSelector`, `quadOddSelector_isOddWeightSelector`, `card_isOddWeightSelector`,
  `oddWeightSelector_fiber_eq_bentDualZMod2`.
- `card_bent_almostMMForm_eq`, `walshHadamardInt_almostMMForm_mem_five_values`,
  `walshHadamardInt_almostMMForm_mem_five_values_of_isTwoFlatPartition`.

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265v1`):

- Section 3 intro (L442 & L736): `exists_bijective_extension_of_isRegularFiber_four`,
  `exists_bijective_extension_of_isTwoFlatPartition`.
- Theorem 3.1 (L448–496): `isBentZMod2_almostMMForm_iff`,
  `fiberWeight_eq_one_or_three_of_isTwoFlatPartition_of_hasOddFiberWeights`.
- Corollary 3.3 (L501–507):
  `hammingNorm_eq_two_pow_add_two_mul_card_weight_three`,
  `hammingNorm_bounds_of_isBentZMod2_almostMMForm`.
- Theorem 3.4 (Eq. (3.2), L509–541): `quadOddSelector`,
  `sum_zmod2SignInt_fin_four_of_odd`, `strictPairSum`, `strictPairSum_congr_order`, `zmod2LexLT`,
  `instIsStrictTotalOrderZMod2LexLT`, `bentDualZMod2_almostMMForm`,
  `bentDualZMod2_almostMMForm_lex`.
- Remark 3.5 (L543–546): `IsOddWeightSelector`, `quadOddSelector_isOddWeightSelector`,
  `card_isOddWeightSelector`, `oddWeightSelector_fiber_eq_bentDualZMod2`.
- Corollary 3.6 (L548–560): `card_bent_almostMMForm_eq`.
- Remark 3.9 (L596–599; note that the closing sentence contains a minor prose subscript typo
  writing $\mathcal{GMM}_{m-1}$ for $\mathcal{GMM}_{m+1}$):
  `walshHadamardInt_almostMMForm_mem_five_values`,
  `walshHadamardInt_almostMMForm_mem_five_values_of_isTwoFlatPartition`.
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

/-- Scoped decidability of `BooleanFunction.IsBentZMod2` via finite Walsh–Hadamard inspection. -/
scoped instance instDecidableIsBentZMod2 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Decidable (IsBentZMod2 f) :=
  decidable_of_iff' _ isBentZMod2_iff

/-! ### Bentness Characterization in $\mathcal{GMM}_{m+1}$ -/

private lemma abs_sum_zmod2SignInt_eq_two_iff_sum_eq_one {α : Type*} {s : Finset α}
    (hs : s.card = 4) (g : α → ZMod 2) :
    |∑ y ∈ s, zmod2SignInt (g y)| = 2 ↔ (∑ y ∈ s, g y) = 1 := by
  classical
  rw [sum_zmod2SignInt_eq_card_sub_two_mul, hs, abs_eq (by norm_num : (0 : ℤ) ≤ 2),
    sum_zmod2_eq_one_iff_odd_card_filter]
  have hle : (s.filter (fun y ↦ g y = 1)).card ≤ 4 :=
    (Finset.card_filter_le s _).trans (le_of_eq hs)
  constructor
  · intro habs
    have h13 : (s.filter (fun y ↦ g y = 1)).card = 1 ∨
        (s.filter (fun y ↦ g y = 1)).card = 3 := by omega
    rcases h13 with h1 | h3 <;> [rw [h1]; rw [h3]] <;> decide
  · rintro ⟨k, hk⟩
    omega

private lemma sum_dotProduct_right {α : Type*} {p : ℕ} (s : Finset α)
    (b : Fin p → ZMod 2) (f : α → Fin p → ZMod 2) :
    (∑ y ∈ s, dotProduct b (f y)) = dotProduct b (∑ y ∈ s, f y) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Necessary and sufficient conditions for bentness of $f(x, y) = x \cdot \phi(y) + h(y)$ in the
almost Maiorana–McFarland class $\mathcal{GMM}_{m+1}$ ($m \ge 1$): $f$ is bent on
$\mathbb{F}_2^{2m}$ if and only if the fibers $\{\phi^{-1}(a) \mid a \in \mathbb{F}_2^{m-1}\}$
partition $\mathbb{F}_2^{m+1}$ into $2$-dimensional affine subspaces and every fiber restriction
$h|_{\phi^{-1}(a)}$ has odd Hamming weight. -/
theorem isBentZMod2_almostMMForm_iff {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    IsBentZMod2 (almostMMForm hm φ h) ↔ IsTwoFlatPartition φ ∧ HasOddFiberWeights φ h := by
  rw [almostMMForm_def, isBentZMod2_evenMMForm_iff_regular_and_fiber_walsh hm]
  rw [show 2 ^ (2 * 1) = 4 by norm_num, show (2 : ℤ) ^ 1 = 2 by norm_num]
  constructor
  · rintro ⟨hreg, hw⟩
    have hcard : ∀ a : Fin (m - 1) → ZMod 2, (fiberFinset φ a).card = 4 :=
      card_fiberFinset_of_isRegularFiber hreg
    have hlin : ∀ (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2),
        (∑ y ∈ fiberFinset φ a, h y) + dotProduct b (∑ y ∈ fiberFinset φ a, y) = 1 := by
      intro a b
      have h1 := (abs_sum_zmod2SignInt_eq_two_iff_sum_eq_one (hcard a)
        (fun y ↦ h y + dotProduct b y)).mp (hw a b)
      rwa [Finset.sum_add_distrib, sum_dotProduct_right] at h1
    have hh_sum : ∀ a : Fin (m - 1) → ZMod 2, (∑ y ∈ fiberFinset φ a, h y) = 1 := by
      intro a
      simpa using hlin a 0
    refine ⟨isTwoFlatPartition_iff_card_four_and_sum_zero.mpr fun a ↦ ⟨hcard a, ?_⟩,
      hasOddFiberWeights_iff_sum_eq_one.mpr hh_sum⟩
    ext i
    have hb := hlin a (Pi.single i 1)
    have hdot : dotProduct (Pi.single i (1 : ZMod 2)) (∑ y ∈ fiberFinset φ a, y) =
        (∑ y ∈ fiberFinset φ a, y) i := by
      simp [dotProduct, Pi.single_apply]
    rw [hh_sum a, hdot] at hb
    have h0 : 1 + (∑ y ∈ fiberFinset φ a, y) i = 1 + 0 := by rwa [add_zero]
    simpa using add_left_cancel h0
  · rintro ⟨hφ, hh⟩
    refine ⟨isRegularFiber_four_of_isTwoFlatPartition hφ, fun a b ↦ ?_⟩
    rcases isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a with ⟨hcard, hsum0⟩
    rw [abs_sum_zmod2SignInt_eq_two_iff_sum_eq_one hcard, Finset.sum_add_distrib,
      sum_dotProduct_right, hsum0, dotProduct_zero, add_zero]
    exact hasOddFiberWeights_iff_sum_eq_one.mp hh a

/-- When $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ induces a $2$-flat partition and $h$
has odd weight on every fiber, each fiber weight $\mathrm{wt}(h|_{\phi^{-1}(a)})$ equals $1$ or
$3$. -/
theorem fiberWeight_eq_one_or_three_of_isTwoFlatPartition_of_hasOddFiberWeights {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hφ : IsTwoFlatPartition φ) (hh : HasOddFiberWeights φ h)
    (a : Fin (m - 1) → ZMod 2) :
    fiberWeight φ h a = 1 ∨ fiberWeight φ h a = 3 := by
  have hcard : (fiberFinset φ a).card = 4 :=
    (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1
  have hle : fiberWeight φ h a ≤ 4 := by
    rw [fiberWeight_def]
    exact (Finset.card_filter_le _ _).trans (le_of_eq hcard)
  rcases hasOddFiberWeights_iff.mp hh a with ⟨k, hk⟩
  omega

/-! ### Permutation Extension of $4$-to-$1$ Mappings -/

/-- Every $4$-to-$1$ mapping $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($m \ge 1$)
extends by two Boolean coordinate functions $\psi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^2$ to a
permutation of $\mathbb{F}_2^{m+1}$. -/
theorem exists_bijective_extension_of_isRegularFiber_four {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (hreg : IsRegularFiber 4 φ) :
    ∃ ψ : (Fin (m + 1) → ZMod 2) → (Fin 2 → ZMod 2),
      Function.Bijective (fun y : Fin (m + 1) → ZMod 2 ↦
        finCastLinearEquiv (by omega : (m - 1) + 2 = m + 1)
          (blockSplitEquiv (m - 1) 2 (φ y, ψ y))) := by
  have hcard : ∀ a : Fin (m - 1) → ZMod 2,
      Fintype.card (fiberFinset φ a) = Fintype.card (Fin 2 → ZMod 2) := by
    intro a
    rw [Fintype.card_coe, card_fiberFinset_of_isRegularFiber hreg a]
    decide
  let e : ∀ a : Fin (m - 1) → ZMod 2, fiberFinset φ a ≃ (Fin 2 → ZMod 2) :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  let ψ : (Fin (m + 1) → ZMod 2) → (Fin 2 → ZMod 2) :=
    fun y ↦ e (φ y) ⟨y, mem_fiberFinset_iff.mpr rfl⟩
  have hψ_eq : ∀ (a : Fin (m - 1) → ZMod 2) (y : Fin (m + 1) → ZMod 2) (hy : φ y = a),
      ψ y = e a ⟨y, mem_fiberFinset_iff.mpr hy⟩ := by
    intro a y hy
    subst hy
    rfl
  refine ⟨ψ, Finite.injective_iff_bijective.mp fun y₁ y₂ hEq ↦ ?_⟩
  have hpair : (φ y₁, ψ y₁) = (φ y₂, ψ y₂) :=
    (blockSplitEquiv (m - 1) 2).injective ((finCastLinearEquiv _).injective hEq)
  have hφ_eq : φ y₁ = φ y₂ := congrArg Prod.fst hpair
  have hψ_val : ψ y₁ = ψ y₂ := congrArg Prod.snd hpair
  rw [hψ_eq (φ y₁) y₁ rfl, hψ_eq (φ y₁) y₂ hφ_eq.symm] at hψ_val
  exact congrArg Subtype.val ((e (φ y₁)).injective hψ_val)

/-- Every mapping $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($m \ge 1$) inducing a
partition of $\mathbb{F}_2^{m+1}$ into $2$-dimensional affine subspaces extends by two coordinate
functions to a permutation of $\mathbb{F}_2^{m+1}$. -/
theorem exists_bijective_extension_of_isTwoFlatPartition {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (hφ : IsTwoFlatPartition φ) :
    ∃ ψ : (Fin (m + 1) → ZMod 2) → (Fin 2 → ZMod 2),
      Function.Bijective (fun y : Fin (m + 1) → ZMod 2 ↦
        finCastLinearEquiv (by omega : (m - 1) + 2 = m + 1)
          (blockSplitEquiv (m - 1) 2 (φ y, ψ y))) :=
  exists_bijective_extension_of_isRegularFiber_four hm
    (isRegularFiber_four_of_isTwoFlatPartition hφ)

/-! ### Hamming Weight Formula and Bounds for $h$ -/

/-- Exact Hamming weight decomposition $\mathrm{wt}(h) = 2^{m-1} + 2 |N_3|$ in terms of the set
$N_3 = \{a \in \mathbb{F}_2^{m-1} \mid \mathrm{wt}(h|_{\phi^{-1}(a)}) = 3\}$ of weight-$3$ fibers
when $\phi$ induces a $2$-flat partition and $h$ has odd fiber weights. -/
theorem hammingNorm_eq_two_pow_add_two_mul_card_weight_three {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hφ : IsTwoFlatPartition φ) (hh : HasOddFiberWeights φ h) :
    hammingNorm h =
      2 ^ (m - 1) +
        2 * (Finset.univ.filter (fun a : Fin (m - 1) → ZMod 2 ↦ fiberWeight φ h a = 3)).card := by
  rw [hammingNorm_zmod2_eq_card_filter_one, ← sum_fiberWeight_eq_card_filter_one φ h]
  have hterm : ∀ a : Fin (m - 1) → ZMod 2,
      fiberWeight φ h a = 1 + 2 * (if fiberWeight φ h a = 3 then 1 else 0) := by
    intro a
    rcases fiberWeight_eq_one_or_three_of_isTwoFlatPartition_of_hasOddFiberWeights hφ hh a with
      h1 | h3
    · simp [h1]
    · simp [h3]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp [ZMod.card]

/-- Sharp Hamming weight bounds $2^{m-1} \le \mathrm{wt}(h) \le 3 \cdot 2^{m-1}$ for any bent
Boolean function $f(x, y) = x \cdot \phi(y) + h(y)$ in $\mathcal{GMM}_{m+1}$. -/
theorem hammingNorm_bounds_of_isBentZMod2_almostMMForm {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm φ h)) :
    2 ^ (m - 1) ≤ hammingNorm h ∧ hammingNorm h ≤ 3 * 2 ^ (m - 1) := by
  rcases (isBentZMod2_almostMMForm_iff hm φ h).mp hbent with ⟨hφ, hh⟩
  rw [hammingNorm_eq_two_pow_add_two_mul_card_weight_three hφ hh]
  have hcard :
      (Finset.univ.filter (fun a : Fin (m - 1) → ZMod 2 ↦ fiberWeight φ h a = 3)).card ≤
        2 ^ (m - 1) := by
    calc
      (Finset.univ.filter (fun a : Fin (m - 1) → ZMod 2 ↦ fiberWeight φ h a = 3)).card ≤
          (Finset.univ : Finset (Fin (m - 1) → ZMod 2)).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ (m - 1) := by simp [ZMod.card]
  omega

/-! ### Symmetric Degree-$2$ Selector, Strict-Order Pair Sum, and Dual Bent Formula -/

/-- Symmetric homogeneous quadratic Boolean function
$g(z_0, z_1, z_2, z_3) = \sum_{0 \le i < j \le 3} z_i z_j$ on $\mathbb{F}_2^4$, which evaluates to
$0$ on weight-$1$ vectors and $1$ on weight-$3$ vectors. -/
def quadOddSelector (z : Fin 4 → ZMod 2) : ZMod 2 :=
  z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3

lemma quadOddSelector_def :
    quadOddSelector = fun z : Fin 4 → ZMod 2 ↦
      z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 := by rfl

@[simp, grind =] lemma quadOddSelector_apply (z : Fin 4 → ZMod 2) :
    quadOddSelector z =
      z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 := by rfl

/-- On vectors $z \in \mathbb{F}_2^4$ of Hamming weight $1$, `quadOddSelector z` equals $0$. -/
theorem quadOddSelector_eq_of_hammingNorm_one {z : Fin 4 → ZMod 2} (hz : hammingNorm z = 1) :
    quadOddSelector z = 0 := by
  revert z hz
  decide

/-- On vectors $z \in \mathbb{F}_2^4$ of Hamming weight $3$, `quadOddSelector z` equals $1$. -/
theorem quadOddSelector_eq_of_hammingNorm_three {z : Fin 4 → ZMod 2} (hz : hammingNorm z = 3) :
    quadOddSelector z = 1 := by
  revert z hz
  decide

/-- Four-point character identity $\sum_{i=0}^3 (-1)^{z_i} = 2 (-1)^{g(z)}$ for every odd-weight
vector $z \in \mathbb{F}_2^4$. -/
theorem sum_zmod2SignInt_fin_four_of_odd {z : Fin 4 → ZMod 2} (hodd : Odd (hammingNorm z)) :
    (∑ i : Fin 4, zmod2SignInt (z i)) = 2 * zmod2SignInt (quadOddSelector z) := by
  have hmod : hammingNorm z % 2 = 1 := Nat.odd_iff.mp hodd
  revert z hmod
  decide

/-- Sum $\sum_{x, y \in s,\, r(x, y)} u(x) u(y)$ of pairwise products over strictly ordered pairs
in a finite set $s$ with respect to a relation $r$. -/
noncomputable def strictPairSum {α R : Type*} [CommSemiring R]
    (r : α → α → Prop) (s : Finset α) (u : α → R) : R := by
  classical
  exact ∑ p ∈ (s ×ˢ s).filter (fun p ↦ r p.1 p.2), u p.1 * u p.2

lemma strictPairSum_def {α R : Type*} [CommSemiring R]
    (r : α → α → Prop) (s : Finset α) (u : α → R) :
    strictPairSum r s u =
      ∑ p ∈ @Finset.filter (α × α) (fun p ↦ r p.1 p.2) (fun _ ↦ Classical.propDecidable _)
        (s ×ˢ s), u p.1 * u p.2 := by rfl

lemma strictPairSum_eq_sum_filter {α R : Type*} [CommSemiring R]
    (r : α → α → Prop) [DecidableRel r] (s : Finset α) (u : α → R) :
    strictPairSum r s u = ∑ p ∈ (s ×ˢ s).filter (fun p ↦ r p.1 p.2), u p.1 * u p.2 := by
  rw [strictPairSum_def]
  congr 1
  exact Finset.filter_congr_decidable (s ×ˢ s) (fun p ↦ r p.1 p.2) _

/-- Order-independence of `strictPairSum`: in any commutative semiring $R$, the sum of pairwise
products over strictly ordered pairs in $s$ is identical for any two strict total orders $r_1$ and
$r_2$ on $\alpha$. -/
theorem strictPairSum_congr_order {α R : Type*} [CommSemiring R]
    (r₁ r₂ : α → α → Prop) [IsStrictTotalOrder α r₁] [IsStrictTotalOrder α r₂]
    (s : Finset α) (u : α → R) :
    strictPairSum r₁ s u = strictPairSum r₂ s u := by
  classical
  rw [strictPairSum_eq_sum_filter, strictPairSum_eq_sum_filter]
  refine Finset.sum_bij (fun p _ ↦ if r₂ p.1 p.2 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hps, hr₁⟩
    rcases Finset.mem_product.mp hps with ⟨hp1, hp2⟩
    have hne : p.1 ≠ p.2 := fun heq ↦ irrefl_of r₁ p.1 (heq ▸ hr₁)
    by_cases hr₂ : r₂ p.1 p.2
    · simp [hr₂, hp1, hp2]
    · have hr₂' : r₂ p.2 p.1 := by
        rcases trichotomous_of r₂ p.1 p.2 with h | h | h
        · exact False.elim (hr₂ h)
        · exact False.elim (hne h)
        · exact h
      simp [hr₂, hp1, hp2, hr₂']
  · intro p₁ hp₁ p₂ hp₂ heq
    have hr₁_1 : r₁ p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hr₁_2 : r₁ p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
    by_cases h1 : r₂ p₁.1 p₁.2 <;> by_cases h2 : r₂ p₂.1 p₂.2 <;>
      simp only [h1, h2, ↓reduceIte] at heq
    · exact heq
    · have hrev : r₁ p₂.2 p₂.1 := by simpa [heq] using hr₁_1
      exact False.elim (irrefl_of r₁ p₂.1 (IsTrans.trans p₂.1 p₂.2 p₂.1 hr₁_2 hrev))
    · have hrev : r₁ p₁.2 p₁.1 := by simpa [← heq] using hr₁_2
      exact False.elim (irrefl_of r₁ p₁.1 (IsTrans.trans p₁.1 p₁.2 p₁.1 hr₁_1 hrev))
    · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqs, hr₂⟩
    rcases Finset.mem_product.mp hqs with ⟨hq1, hq2⟩
    have hne : q.1 ≠ q.2 := fun heq ↦ irrefl_of r₂ q.1 (heq ▸ hr₂)
    rcases trichotomous_of r₁ q.1 q.2 with hr₁ | heq | hr₁'
    · refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2⟩, hr₁⟩, ?_⟩
      simp [hr₂]
    · exact False.elim (hne heq)
    · have hnot_r₂ : ¬ r₂ q.2 q.1 := fun hrev ↦
        irrefl_of r₂ q.1 (IsTrans.trans q.1 q.2 q.1 hr₂ hrev)
      refine ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hr₁'⟩, ?_⟩
      simp [hnot_r₂]
  · intro p _
    by_cases hr₂ : r₂ p.1 p.2
    · simp [hr₂]
    · simp [hr₂, mul_comm]

private lemma strictPairSum_fin_four_lt (z : Fin 4 → ZMod 2) :
    strictPairSum (· < ·) (Finset.univ : Finset (Fin 4)) z = quadOddSelector z := by
  rw [strictPairSum_eq_sum_filter]
  revert z
  decide

/-- For any strict total order $r$ on $\alpha$, any $4$-element subset $s \subseteq \alpha$
enumerated via $e : \mathrm{Fin}\,4 \simeq s$, and any $u : \alpha \to \mathbb{F}_2$,
`strictPairSum r s u` agrees with `quadOddSelector (fun i ↦ u (e i))`. -/
theorem strictPairSum_eq_quadOddSelector {α : Type*}
    (r : α → α → Prop) [IsStrictTotalOrder α r]
    (s : Finset α) (e : Fin 4 ≃ s) (u : α → ZMod 2) :
    strictPairSum r s u = quadOddSelector (fun i ↦ u (e i).1) := by
  classical
  let f : Fin 4 → α := fun i ↦ (e i).1
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hsto : IsStrictTotalOrder (Fin 4) (InvImage r f) := InvImage.isStrictTotalOrder hf
  have hpull : strictPairSum r s u =
      strictPairSum (InvImage r f) (Finset.univ : Finset (Fin 4)) (fun i ↦ u (f i)) := by
    rw [strictPairSum_eq_sum_filter, strictPairSum_eq_sum_filter]
    symm
    refine Finset.sum_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hr : r (f p.1) (f p.2) := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e p.1).2, (e p.2).2⟩, hr⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (hf (congrArg Prod.fst heq)) (hf (congrArg Prod.snd heq))
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqs, hr⟩
      rcases Finset.mem_product.mp hqs with ⟨hq1, hq2⟩
      refine ⟨(e.symm ⟨q.1, hq1⟩, e.symm ⟨q.2, hq2⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        simpa [InvImage, f] using hr
      · simp [f]
    · intro p _
      rfl
  rw [hpull, strictPairSum_congr_order (InvImage r f) (· < ·), strictPairSum_fin_four_lt]

/-- Canonical lexicographic strict order on $\mathbb{F}_2^p$, comparing coordinates in increasing
index order via `ZMod.val` ($0 < 1$). -/
def zmod2LexLT {p : ℕ} : (Fin p → ZMod 2) → (Fin p → ZMod 2) → Prop :=
  Pi.Lex (· < ·) (@fun _ : Fin p ↦ InvImage (· < ·) ZMod.val)

lemma zmod2LexLT_def {p : ℕ} :
    (@zmod2LexLT p) = Pi.Lex (· < ·) (@fun _ : Fin p ↦ InvImage (· < ·) ZMod.val) := by rfl

@[simp, grind =] lemma zmod2LexLT_iff {p : ℕ} {x y : Fin p → ZMod 2} :
    zmod2LexLT x y ↔
      ∃ i : Fin p, (∀ j : Fin p, j < i → x j = y j) ∧ (x i).val < (y i).val := by rfl

/-- The lexicographic relation `zmod2LexLT` is a strict total order on $\mathbb{F}_2^p$. -/
instance instIsStrictTotalOrderZMod2LexLT {p : ℕ} :
    IsStrictTotalOrder (Fin p → ZMod 2) zmod2LexLT := by
  have hval : IsStrictTotalOrder (ZMod 2) (InvImage (· < ·) ZMod.val) :=
    InvImage.isStrictTotalOrder (ZMod.val_injective 2)
  refine
    { irrefl := fun a ⟨i, _, hi⟩ ↦ Nat.lt_irrefl (a i).val hi
      trans := fun a b c ⟨i₁, h₁, lt₁⟩ ⟨i₂, h₂, lt₂⟩ ↦ ?_
      trichotomous := (Pi.trichotomous_lex (· < ·)
        (@fun _ : Fin p ↦ InvImage (· < ·) ZMod.val)).trichotomous }
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · exact ⟨i₁, fun j hj ↦ (h₁ j hj).trans (h₂ j (hj.trans h)), by simpa [h₂ i₁ h] using lt₁⟩
  · exact ⟨i₁, fun j hj ↦ (h₁ j hj).trans (h₂ j hj), lt₁.trans lt₂⟩
  · exact ⟨i₂, fun j hj ↦ (h₁ j (hj.trans h)).trans (h₂ j hj), by simpa [h₁ i₂ h] using lt₂⟩

private lemma odd_hammingNorm_fiber_enum {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hφ : IsTwoFlatPartition φ) (hh : HasOddFiberWeights φ h)
    (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2)
    (e : Fin 4 ≃ fiberFinset φ a) :
    Odd (hammingNorm (fun i : Fin 4 ↦ h (e i).1 + dotProduct b (e i).1)) := by
  rw [hammingNorm_zmod2_eq_card_filter_one, ← sum_zmod2_eq_one_iff_odd_card_filter]
  have hsum_eq : (∑ i : Fin 4, (h (e i).1 + dotProduct b (e i).1)) =
      ∑ y ∈ fiberFinset φ a, (h y + dotProduct b y) := by
    rw [Fintype.sum_equiv e _ (fun y : fiberFinset φ a ↦ h y.1 + dotProduct b y.1)
      (fun _ ↦ rfl), Finset.sum_coe_sort (fiberFinset φ a) (fun y ↦ h y + dotProduct b y)]
  rw [hsum_eq, Finset.sum_add_distrib, sum_dotProduct_right,
    (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).2, dotProduct_zero, add_zero]
  exact hasOddFiberWeights_iff_sum_eq_one.mp hh a

/-- Explicit dual bent function formula in $\mathcal{GMM}_{m+1}$: for any bent function
$f(x, y) = x \cdot \phi(y) + h(y)$ ($m \ge 1$) and any strict total order $r$ on
$\mathbb{F}_2^{m+1}$,
$f^*(a, b) = \sum_{y, y' \in \phi^{-1}(a),\, r(y, y')} (h(y) + b \cdot y)(h(y') + b \cdot y')$. -/
theorem bentDualZMod2_almostMMForm {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm φ h))
    (r : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) → Prop)
    [IsStrictTotalOrder (Fin (m + 1) → ZMod 2) r]
    (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2) :
    bentDualZMod2 (almostMMForm hm φ h) (evenBlockEquiv m 1 hm (a, b)) =
      strictPairSum r (fiberFinset φ a) (fun y ↦ h y + dotProduct b y) := by
  rcases (isBentZMod2_almostMMForm_iff hm φ h).mp hbent with ⟨hφ, hh⟩
  have hcard : Fintype.card (Fin 4) = Fintype.card (fiberFinset φ a) := by
    rw [Fintype.card_fin, Fintype.card_coe,
      (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1]
  let e : Fin 4 ≃ fiberFinset φ a := Fintype.equivOfCardEq hcard
  have hodd : Odd (hammingNorm (fun i : Fin 4 ↦ h (e i).1 + dotProduct b (e i).1)) :=
    odd_hammingNorm_fiber_enum hφ hh a b e
  have hwalsh₁ :=
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hbent
      (evenBlockEquiv m 1 hm (a, b))
  have hwalsh₂ :
      walshHadamardInt (almostMMForm hm φ h) (evenBlockEquiv m 1 hm (a, b)) =
        (2 : ℤ) ^ m *
          zmod2SignInt (strictPairSum r (fiberFinset φ a) (fun y ↦ h y + dotProduct b y)) := by
    rw [walshHadamardInt_almostMMForm, strictPairSum_eq_quadOddSelector r (fiberFinset φ a) e]
    have hsum_e :
        (∑ y ∈ fiberFinset φ a, zmod2SignInt (h y + dotProduct b y)) =
          ∑ i : Fin 4, zmod2SignInt (h (e i).1 + dotProduct b (e i).1) := by
      rw [← Finset.sum_coe_sort (fiberFinset φ a) (fun y ↦ zmod2SignInt (h y + dotProduct b y))]
      exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    rw [hsum_e, sum_zmod2SignInt_fin_four_of_odd hodd, ← mul_assoc]
    congr 1
    calc
      (2 : ℤ) ^ (m - 1) * 2 = (2 : ℤ) ^ (m - 1) * (2 : ℤ) ^ 1 := by ring
      _ = (2 : ℤ) ^ m := by rw [← pow_add, show m - 1 + 1 = m by omega]
  have hsign := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ m ≠ 0) (hwalsh₁.symm.trans hwalsh₂)
  exact zmod2SignInt_injective hsign

/-- Lexicographic specialization of the dual bent function formula in $\mathcal{GMM}_{m+1}$ using
`zmod2LexLT`. -/
theorem bentDualZMod2_almostMMForm_lex {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm φ h))
    (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2) :
    bentDualZMod2 (almostMMForm hm φ h) (evenBlockEquiv m 1 hm (a, b)) =
      strictPairSum zmod2LexLT (fiberFinset φ a) (fun y ↦ h y + dotProduct b y) :=
  bentDualZMod2_almostMMForm hm hbent zmod2LexLT a b

/-! ### Odd-Weight Selector Family and Representation Invariance -/

/-- A Boolean function $g : \mathbb{F}_2^4 \to \mathbb{F}_2$ is an *odd-weight selector* if
$g(z) = 0$ for all weight-$1$ vectors $z \in \mathbb{F}_2^4$ and $g(z) = 1$ for all weight-$3$
vectors $z \in \mathbb{F}_2^4$. -/
def IsOddWeightSelector (g : (Fin 4 → ZMod 2) → ZMod 2) : Prop :=
  (∀ z : Fin 4 → ZMod 2, hammingNorm z = 1 → g z = 0) ∧
    (∀ z : Fin 4 → ZMod 2, hammingNorm z = 3 → g z = 1)

lemma isOddWeightSelector_def (g : (Fin 4 → ZMod 2) → ZMod 2) :
    IsOddWeightSelector g =
      ((∀ z : Fin 4 → ZMod 2, hammingNorm z = 1 → g z = 0) ∧
        (∀ z : Fin 4 → ZMod 2, hammingNorm z = 3 → g z = 1)) := by rfl

@[simp, grind =] lemma isOddWeightSelector_iff {g : (Fin 4 → ZMod 2) → ZMod 2} :
    IsOddWeightSelector g ↔
      (∀ z : Fin 4 → ZMod 2, hammingNorm z = 1 → g z = 0) ∧
        (∀ z : Fin 4 → ZMod 2, hammingNorm z = 3 → g z = 1) := by rfl

/-- The homogeneous quadratic selector `quadOddSelector` is an odd-weight selector on
$\mathbb{F}_2^4$. -/
theorem quadOddSelector_isOddWeightSelector : IsOddWeightSelector quadOddSelector :=
  isOddWeightSelector_iff.mpr
    ⟨fun _ hz ↦ quadOddSelector_eq_of_hammingNorm_one hz,
     fun _ hz ↦ quadOddSelector_eq_of_hammingNorm_three hz⟩

/-- Every odd-weight selector agrees with `quadOddSelector` on all odd-weight inputs in
$\mathbb{F}_2^4$. -/
theorem eq_quadOddSelector_of_isOddWeightSelector_of_odd {g : (Fin 4 → ZMod 2) → ZMod 2}
    (hg : IsOddWeightSelector g) {z : Fin 4 → ZMod 2} (hodd : Odd (hammingNorm z)) :
    g z = quadOddSelector z := by
  rcases isOddWeightSelector_iff.mp hg with ⟨hg1, hg3⟩
  have hle : hammingNorm z ≤ 4 := by
    rw [hammingNorm_zmod2_eq_card_filter_one]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rcases hodd with ⟨k, hk⟩
  have h13 : hammingNorm z = 1 ∨ hammingNorm z = 3 := by omega
  rcases h13 with h1 | h3
  · rw [hg1 z h1, quadOddSelector_eq_of_hammingNorm_one h1]
  · rw [hg3 z h3, quadOddSelector_eq_of_hammingNorm_three h3]

/-- There are $2^8 = 256$ Boolean functions $g : \mathbb{F}_2^4 \to \mathbb{F}_2$ satisfying
$g(z) = 0$ on weight-$1$ inputs and $g(z) = 1$ on weight-$3$ inputs, corresponding to arbitrary
choices on the $8$ even-weight vectors of $\mathbb{F}_2^4$. -/
theorem card_isOddWeightSelector :
    (Finset.univ.filter (fun g : (Fin 4 → ZMod 2) → ZMod 2 ↦
      (∀ z, hammingNorm z = 1 → g z = 0) ∧ (∀ z, hammingNorm z = 3 → g z = 1))).card = 256 := by
  let EvenVec := {z : Fin 4 → ZMod 2 // hammingNorm z ≠ 1 ∧ hammingNorm z ≠ 3}
  let extFun : (EvenVec → ZMod 2) → ((Fin 4 → ZMod 2) → ZMod 2) :=
    fun f z ↦
      if h1 : hammingNorm z = 1 then 0
      else if h3 : hammingNorm z = 3 then 1
      else f ⟨z, h1, h3⟩
  have hbij :
      (Finset.univ.filter (fun g : (Fin 4 → ZMod 2) → ZMod 2 ↦
        (∀ z, hammingNorm z = 1 → g z = 0) ∧ (∀ z, hammingNorm z = 3 → g z = 1))).card =
      (Finset.univ : Finset (EvenVec → ZMod 2)).card := by
    symm
    refine Finset.card_bij (fun f _ ↦ extFun f) ?_ ?_ ?_
    · intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
      · simp [extFun, hz]
      · simp [extFun, hz]
    · intro f₁ _ f₂ _ heq
      ext ⟨z, h1, h3⟩
      have hz := congrFun heq z
      simpa [extFun, h1, h3] using hz
    · intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨hg1, hg3⟩
      refine ⟨fun u ↦ g u.1, Finset.mem_univ _, ?_⟩
      ext z
      by_cases h1 : hammingNorm z = 1
      · simp [extFun, h1, hg1 z h1]
      · by_cases h3 : hammingNorm z = 3
        · simp [extFun, h3, hg3 z h3]
        · simp [extFun, h1, h3]
  have hcard_even : Fintype.card EvenVec = 8 := by
    rw [Fintype.card_subtype]
    decide
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, hcard_even]
  norm_num

/-- Invariance of the dual bent representation across all $256$ odd-weight selectors and all fiber
enumerations: for any odd-weight selector $g : \mathbb{F}_2^4 \to \mathbb{F}_2$ and any bijection
$e : \mathrm{Fin}\,4 \simeq \phi^{-1}(a)$, evaluating $g$ on
$(h(y_i) + b \cdot y_i)_{i=0}^3$ yields $f^*(a, b)$. -/
theorem oddWeightSelector_fiber_eq_bentDualZMod2 {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm φ h))
    {g : (Fin 4 → ZMod 2) → ZMod 2} (hg : IsOddWeightSelector g)
    (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2)
    (e : Fin 4 ≃ fiberFinset φ a) :
    g (fun i ↦ h (e i).1 + dotProduct b (e i).1) =
      bentDualZMod2 (almostMMForm hm φ h) (evenBlockEquiv m 1 hm (a, b)) := by
  rcases (isBentZMod2_almostMMForm_iff hm φ h).mp hbent with ⟨hφ, hh⟩
  have hodd := odd_hammingNorm_fiber_enum hφ hh a b e
  rw [eq_quadOddSelector_of_isOddWeightSelector_of_odd hg hodd,
    ← strictPairSum_eq_quadOddSelector zmod2LexLT (fiberFinset φ a) e
      (fun y ↦ h y + dotProduct b y),
    ← bentDualZMod2_almostMMForm_lex hm hbent a b]

/-! ### Exact Enumeration of Bent Functions for a Fixed $2$-Flat Partition -/

private lemma card_odd_sum_fin_four :
    Fintype.card {z : Fin 4 → ZMod 2 // (∑ i : Fin 4, z i) = 1} = 8 := by
  rw [Fintype.card_subtype]
  decide

/-- For any fixed mapping $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($m \ge 1$) whose
fibers partition $\mathbb{F}_2^{m+1}$ into $2$-dimensional affine subspaces, there are
$2^{3 \cdot 2^{m-1}}$ Boolean functions $h : \mathbb{F}_2^{m+1} \to \mathbb{F}_2$ such that
$f(x, y) = x \cdot \phi(y) + h(y)$ is bent. -/
theorem card_bent_almostMMForm_eq {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (hφ : IsTwoFlatPartition φ) :
    (Finset.univ.filter (fun h : (Fin (m + 1) → ZMod 2) → ZMod 2 ↦
      IsBentZMod2 (almostMMForm hm φ h))).card = 2 ^ (3 * 2 ^ (m - 1)) := by
  classical
  let OddChoice :=
    ∀ a : Fin (m - 1) → ZMod 2,
      {f : fiberFinset φ a → ZMod 2 // (∑ y : fiberFinset φ a, f y) = 1}
  let assemble : OddChoice → ((Fin (m + 1) → ZMod 2) → ZMod 2) :=
    fun F y ↦ (F (φ y)).1 ⟨y, mem_fiberFinset_iff.mpr rfl⟩
  have hassemble_apply :
      ∀ (F : OddChoice) (a : Fin (m - 1) → ZMod 2) (y : Fin (m + 1) → ZMod 2) (hy : φ y = a),
        assemble F y = (F a).1 ⟨y, mem_fiberFinset_iff.mpr hy⟩ := by
    intro F a y hy
    subst hy
    rfl
  have hbij :
      (Finset.univ.filter (fun h : (Fin (m + 1) → ZMod 2) → ZMod 2 ↦
        IsBentZMod2 (almostMMForm hm φ h))).card =
      (Finset.univ : Finset OddChoice).card := by
    symm
    refine Finset.card_bij (fun F _ ↦ assemble F) ?_ ?_ ?_
    · intro F _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isBentZMod2_almostMMForm_iff hm φ (assemble F)).mpr ⟨hφ, ?_⟩⟩
      refine hasOddFiberWeights_iff_sum_eq_one.mpr fun a ↦ ?_
      rw [← Finset.sum_coe_sort (fiberFinset φ a)]
      have hcongr : ∀ y : fiberFinset φ a, assemble F y.1 = (F a).1 y := fun y ↦ by
        simpa using hassemble_apply F a y.1 (mem_fiberFinset_iff.mp y.2)
      simp_rw [hcongr]
      exact (F a).2
    · intro F₁ _ F₂ _ heq
      ext a y
      have hy1 := hassemble_apply F₁ a y.1 (mem_fiberFinset_iff.mp y.2)
      have hy2 := hassemble_apply F₂ a y.1 (mem_fiberFinset_iff.mp y.2)
      have hpt := congrFun heq y.1
      simpa [hy1, hy2] using hpt
    · intro h hh_mem
      have hh : HasOddFiberWeights φ h :=
        ((isBentZMod2_almostMMForm_iff hm φ h).mp (Finset.mem_filter.mp hh_mem).2).2
      let F : OddChoice := fun a ↦
        ⟨fun y ↦ h y.1, by
          rw [Finset.sum_coe_sort (fiberFinset φ a)]
          exact hasOddFiberWeights_iff_sum_eq_one.mp hh a⟩
      refine ⟨F, Finset.mem_univ _, ?_⟩
      ext y
      rfl
  have hfiber_card :
      ∀ a : Fin (m - 1) → ZMod 2,
        Fintype.card {f : fiberFinset φ a → ZMod 2 // (∑ y : fiberFinset φ a, f y) = 1} = 8 := by
    intro a
    have hcard4 : Fintype.card (Fin 4) = Fintype.card (fiberFinset φ a) := by
      rw [Fintype.card_fin, Fintype.card_coe,
        (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1]
    let e : Fin 4 ≃ fiberFinset φ a := Fintype.equivOfCardEq hcard4
    let eqv :
        {f : fiberFinset φ a → ZMod 2 // (∑ y : fiberFinset φ a, f y) = 1} ≃
          {z : Fin 4 → ZMod 2 // (∑ i : Fin 4, z i) = 1} :=
      { toFun := fun f ↦
          ⟨fun i ↦ f.1 (e i), by
            rw [Fintype.sum_equiv e _ f.1 (fun _ ↦ rfl)]
            exact f.2⟩
        invFun := fun z ↦
          ⟨fun y ↦ z.1 (e.symm y), by
            rw [Fintype.sum_equiv e.symm _ z.1 (fun _ ↦ rfl)]
            exact z.2⟩
        left_inv := fun f ↦ by ext y; simp
        right_inv := fun z ↦ by ext i; simp }
    rw [Fintype.card_congr eqv, card_odd_sum_fin_four]
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp_rw [hfiber_card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]

/-! ### Five-Valued Walsh Spectrum for Arbitrary $h$ -/

/-- For any $4$-to-$1$ mapping $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($m \ge 1$) and
arbitrary Boolean function $h : \mathbb{F}_2^{m+1} \to \mathbb{F}_2$, every Walsh–Hadamard
coefficient of $f(x, y) = x \cdot \phi(y) + h(y)$ lies in $\{0, \pm 2^m, \pm 2^{m+1}\}$, so $f$ is
necessarily bent, semi-bent, or five-valued in Walsh spectrum. -/
theorem walshHadamardInt_almostMMForm_mem_five_values {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (hreg : IsRegularFiber 4 φ)
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (ω : Fin (2 * m) → ZMod 2) :
    walshHadamardInt (almostMMForm hm φ h) ω ∈
      ({0, (2 : ℤ) ^ m, -((2 : ℤ) ^ m), (2 : ℤ) ^ (m + 1), -((2 : ℤ) ^ (m + 1))} : Set ℤ) := by
  classical
  obtain ⟨⟨a, b⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective ω
  rw [walshHadamardInt_almostMMForm]
  have hcard : (fiberFinset φ a).card = 4 := card_fiberFinset_of_isRegularFiber hreg a
  have hle :
      ((fiberFinset φ a).filter (fun y ↦ h y + dotProduct b y = 1)).card ≤ 4 :=
    (Finset.card_filter_le _ _).trans (le_of_eq hcard)
  have hsum := sum_zmod2SignInt_eq_card_sub_two_mul (fiberFinset φ a)
    (fun y ↦ h y + dotProduct b y)
  rw [hcard] at hsum
  set S := ∑ y ∈ fiberFinset φ a, zmod2SignInt (h y + dotProduct b y)
  have hS : S = 0 ∨ S = 2 ∨ S = -2 ∨ S = 4 ∨ S = -4 := by omega
  have hm1 : (2 : ℤ) ^ (m - 1) * 2 = (2 : ℤ) ^ m := by
    calc
      (2 : ℤ) ^ (m - 1) * 2 = (2 : ℤ) ^ (m - 1) * (2 : ℤ) ^ 1 := by ring
      _ = (2 : ℤ) ^ m := by rw [← pow_add, show m - 1 + 1 = m by omega]
  have hm2 : (2 : ℤ) ^ (m - 1) * 4 = (2 : ℤ) ^ (m + 1) := by
    calc
      (2 : ℤ) ^ (m - 1) * 4 = (2 : ℤ) ^ (m - 1) * (2 : ℤ) ^ 2 := by ring
      _ = (2 : ℤ) ^ (m + 1) := by rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hS with h0 | h2 | hn2 | h4 | hn4
  · left; rw [h0, mul_zero]
  · right; left; rw [h2, hm1]
  · right; right; left; rw [hn2, mul_neg, hm1]
  · right; right; right; left; rw [h4, hm2]
  · right; right; right; right; rw [hn4, mul_neg, hm2]

/-- Specialization of the five-valued Walsh spectrum bound to any $2$-flat fiber partition
$\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$. -/
theorem walshHadamardInt_almostMMForm_mem_five_values_of_isTwoFlatPartition {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (hφ : IsTwoFlatPartition φ)
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (ω : Fin (2 * m) → ZMod 2) :
    walshHadamardInt (almostMMForm hm φ h) ω ∈
      ({0, (2 : ℤ) ^ m, -((2 : ℤ) ^ m), (2 : ℤ) ^ (m + 1), -((2 : ℤ) ^ (m + 1))} : Set ℤ) :=
  walshHadamardInt_almostMMForm_mem_five_values hm
    (isRegularFiber_four_of_isTwoFlatPartition hφ) h ω

end Papers.arxiv_2508_14265
