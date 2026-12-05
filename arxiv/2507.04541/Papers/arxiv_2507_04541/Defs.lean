module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Iryna Kashuba,
   "Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables",
   arXiv:2507.04541, https://arxiv.org/abs/2507.04541. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Core Definitions for Lie Algebras of Vector Fields in Infinitely Many Variables

This module defines the polynomial and formal power series algebras in countably many variables
indexed by `ℕ`, the Lie algebra `WX F` of all derivations of `PolyX F`, its subalgebras `Wn F n`,
`WInf F`, `WFin F`, `glInf F`, `slN F n`, and `slInf F`, the space `Wtilde F` of formal infinite
vector fields equipped with its `WInf F`-module structure, the canonical embedding
`toWtilde F : WX F →ₗ[F] Wtilde F`, and the fundamental bracket formulas (2)–(4).

All definitions and results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04541.PolyX`, `SeriesX`, `WX`: polynomial algebra $\mathbb{F}[X]$, formal
  power series algebra $\widetilde{\mathbb{F}[X]}$, and Lie algebra $W_X(\mathbb{F})$ of
  derivations.
- `Papers.arxiv_2507_04541.partialOp`, `elemVec`, `cartanVec`, `monomVec`: coordinate partial
  derivatives $\partial/\partial x_i$, elementary linear vector fields $x_i \partial/\partial x_j$,
  Cartan elements $x_i \partial/\partial x_i - x_j \partial/\partial x_j$, and monomial vector
  fields $x^m \partial/\partial x_i$.
- `Papers.arxiv_2507_04541.Wn`, `WInf`, `WFin`: finite-variable subalgebras $W_n(\mathbb{F})$,
  their ascending union $W_\infty(\mathbb{F})$, and the intermediate subalgebra
  $W_{\mathrm{fin}}(\mathbb{F})$.
- `Papers.arxiv_2507_04541.glInf`, `slN`, `slEquivSlN`, `slInf`: embedded general and special
  linear Lie subalgebras inside $W_\infty(\mathbb{F})$ and the explicit Lie algebra isomorphism
  $\mathfrak{sl}_n(\mathbb{F}) \simeq \mathfrak{sl}_n \subseteq W_\infty(\mathbb{F})$.
- `Papers.arxiv_2507_04541.Wtilde`, `toWtilde`, `WtildeX`, `WtildeFin`, `eulerVec`: formal
  infinite vector fields $\widetilde{W}$, the `WInf F`-Lie module structure, canonical embedding
  of $W_X(\mathbb{F})$, and the Euler vector field.
- `Papers.arxiv_2507_04541.lie_partialOp_wtilde_apply`, `lie_elemVec_wtilde_apply`,
  `neg_lie_elemVec_wtilde_apply`, `lie_cartanVec_wtilde_apply`,
  `neg_lie_cartanVec_wtilde_apply`: fundamental commutator formulas (2)–(4).

## Source correspondence

Formalizes Section 1 and the first part of Section 2 (equations (1)–(4)) of Bezushchak–Kashuba
(2025), *Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables*.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04541

open scoped BigOperators

/-! ### Polynomials, Formal Power Series, and Derivations -/

/-- The polynomial algebra $\mathbb{F}[X]$ in countably many variables indexed by `ℕ`. -/
abbrev PolyX (F : Type*) [CommSemiring F] := MvPolynomial ℕ F

/-- The formal power series algebra $\widetilde{\mathbb{F}[X]}$ in countably many variables. -/
abbrev SeriesX (F : Type*) := MvPowerSeries ℕ F

/-- The Lie algebra $W_X(\mathbb{F}) = \mathrm{Der}_{\mathbb{F}}(\mathbb{F}[X])$ of all
derivations of the polynomial algebra in countably many variables. -/
abbrev WX (F : Type*) [CommRing F] := Derivation F (PolyX F) (PolyX F)

/-- Construct a derivation in `WX F` from its values on the indeterminates `MvPolynomial.X i`. -/
noncomputable def mkWX {F : Type*} [CommRing F] (f : ℕ → PolyX F) : WX F :=
  MvPolynomial.mkDerivation F f

@[simp]
theorem mkWX_X {F : Type*} [CommRing F] (f : ℕ → PolyX F) (i : ℕ) :
    mkWX f (MvPolynomial.X i) = f i :=
  MvPolynomial.mkDerivation_X F f i

/-- Two derivations of `PolyX F` agree if they agree on every variable `MvPolynomial.X i`. -/
@[scoped ext]
theorem wx_ext {F : Type*} [CommRing F] {D₁ D₂ : WX F}
    (h : ∀ i, D₁ (MvPolynomial.X i) = D₂ (MvPolynomial.X i)) : D₁ = D₂ :=
  MvPolynomial.derivation_ext h

/-- Expansion of a derivation `D : WX F` on a polynomial `p` over any finite variable set
containing `p.vars`. -/
theorem wx_apply_of_vars_subset {F : Type*} [CommRing F] (D : WX F) {p : PolyX F}
    {s : Finset ℕ} (hs : p.vars ⊆ s) :
    D p = ∑ i ∈ s, MvPolynomial.pderiv i p * D (MvPolynomial.X i) := by
  let D' : WX F :=
    { toFun := fun q ↦ ∑ i ∈ s, MvPolynomial.pderiv i q * D (MvPolynomial.X i)
      map_add' := fun q₁ q₂ ↦ by
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        simp only [(MvPolynomial.pderiv _).map_smul, RingHom.id_apply, smul_mul_assoc,
          Finset.smul_sum]
      map_one_eq_zero' := by
        change (∑ i ∈ s, MvPolynomial.pderiv i (1 : PolyX F) * D (MvPolynomial.X i)) = 0
        simp
      leibniz' := fun q₁ q₂ ↦ by
        change (∑ i ∈ s, MvPolynomial.pderiv i (q₁ * q₂) * D (MvPolynomial.X i)) =
          q₁ * (∑ i ∈ s, MvPolynomial.pderiv i q₂ * D (MvPolynomial.X i)) +
            q₂ * (∑ i ∈ s, MvPolynomial.pderiv i q₁ * D (MvPolynomial.X i))
        simp only [MvPolynomial.pderiv_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        rw [add_comm]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hagree : Set.EqOn (D ∘ MvPolynomial.X) (D' ∘ MvPolynomial.X) (s : Set ℕ) := by
    intro j hj
    have hj' : j ∈ s := hj
    simp only [Function.comp_apply]
    change D (MvPolynomial.X j) =
      ∑ i ∈ s, MvPolynomial.pderiv i (MvPolynomial.X j) * D (MvPolynomial.X i)
    symm
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ (h hj').elim)).trans ?_
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), zero_mul]
    · rw [MvPolynomial.pderiv_X_self, one_mul]
  exact MvPolynomial.derivation_eqOn_supported hagree
    (MvPolynomial.supported_mono (Finset.coe_subset.mpr hs) p.mem_supported_vars)

/-- Chain-rule expansion of `D p` over `p.vars`. -/
theorem wx_apply {F : Type*} [CommRing F] (D : WX F) (p : PolyX F) :
    D p = ∑ i ∈ p.vars, MvPolynomial.pderiv i p * D (MvPolynomial.X i) :=
  wx_apply_of_vars_subset D (Finset.Subset.refl _)

@[scoped simp]
theorem lie_wx_X {F : Type*} [CommRing F] (D₁ D₂ : WX F) (i : ℕ) :
    ⁅D₁, D₂⁆ (MvPolynomial.X i) = D₁ (D₂ (MvPolynomial.X i)) - D₂ (D₁ (MvPolynomial.X i)) :=
  rfl

/-- The coordinate partial derivative $\partial / \partial x_i \in W_X(\mathbb{F})$. -/
noncomputable def partialOp {F : Type*} [CommRing F] (i : ℕ) : WX F :=
  MvPolynomial.pderiv i

@[simp]
theorem partialOp_X {F : Type*} [CommRing F] (i j : ℕ) :
    partialOp (F := F) i (MvPolynomial.X j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [partialOp]
  · simp [partialOp, h, Ne.symm h]

/-- The elementary linear vector field $x_i \frac{\partial}{\partial x_j} \in W_X(\mathbb{F})$. -/
noncomputable def elemVec {F : Type*} [CommRing F] (i j : ℕ) : WX F :=
  mkWX (Pi.single j (MvPolynomial.X i))

@[simp]
theorem elemVec_X {F : Type*} [CommRing F] (i j k : ℕ) :
    elemVec (F := F) i j (MvPolynomial.X k) = if k = j then MvPolynomial.X i else 0 := by
  rw [elemVec, mkWX_X, Pi.single_apply]

/-- The Cartan vector field
$x_i \frac{\partial}{\partial x_i} - x_j \frac{\partial}{\partial x_j} \in W_X(\mathbb{F})$. -/
noncomputable def cartanVec {F : Type*} [CommRing F] (i j : ℕ) : WX F :=
  elemVec i i - elemVec j j

@[simp]
theorem cartanVec_X {F : Type*} [CommRing F] (i j k : ℕ) :
    cartanVec (F := F) i j (MvPolynomial.X k) =
      (if k = i then MvPolynomial.X i else 0) - (if k = j then MvPolynomial.X j else 0) := by
  simp [cartanVec]

/-- The monomial vector field $x^m \frac{\partial}{\partial x_i} \in W_X(\mathbb{F})$. -/
noncomputable def monomVec {F : Type*} [CommRing F] (m : ℕ →₀ ℕ) (i : ℕ) : WX F :=
  mkWX (Pi.single i (MvPolynomial.monomial m 1))

@[simp]
theorem monomVec_X {F : Type*} [CommRing F] (m : ℕ →₀ ℕ) (i k : ℕ) :
    monomVec (F := F) m i (MvPolynomial.X k) = if k = i then MvPolynomial.monomial m 1 else 0 := by
  rw [monomVec, mkWX_X, Pi.single_apply]

/-- Commutation relation for elementary linear vector fields in `WX F`:
$[x_i \partial_j, x_k \partial_l] = \delta_{jk} x_i \partial_l - \delta_{il} x_k \partial_j$. -/
theorem lie_elemVec_elemVec {F : Type*} [CommRing F] (i j k l : ℕ) :
    ⁅elemVec (F := F) i j, elemVec k l⁆ =
      (if j = k then elemVec (F := F) i l else 0) -
        (if l = i then elemVec (F := F) k j else 0) := by
  refine wx_ext fun r ↦ ?_
  change ⁅elemVec (F := F) i j, elemVec k l⁆ (MvPolynomial.X r) =
    (if j = k then elemVec (F := F) i l else 0) (MvPolynomial.X r) -
      (if l = i then elemVec (F := F) k j else 0) (MvPolynomial.X r)
  have h1 : elemVec (F := F) i j (elemVec (F := F) k l (MvPolynomial.X r)) =
      if r = l then (if j = k then MvPolynomial.X i else 0) else 0 := by
    rw [elemVec_X]
    by_cases hrl : r = l
    · simp only [hrl, ↓reduceIte, elemVec_X]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, Ne.symm hjk]
    · simp [hrl]
  have h2 : elemVec (F := F) k l (elemVec (F := F) i j (MvPolynomial.X r)) =
      if r = j then (if l = i then MvPolynomial.X k else 0) else 0 := by
    rw [elemVec_X]
    by_cases hrj : r = j
    · simp only [hrj, ↓reduceIte, elemVec_X]
      by_cases hli : l = i
      · simp [hli]
      · simp [hli, Ne.symm hli]
    · simp [hrj]
  have h3 : (if j = k then elemVec (F := F) i l else 0) (MvPolynomial.X r) =
      if j = k then (if r = l then MvPolynomial.X i else 0) else 0 := by
    by_cases hjk : j = k <;> simp [hjk]
  have h4 : (if l = i then elemVec (F := F) k j else 0) (MvPolynomial.X r) =
      if l = i then (if r = j then MvPolynomial.X k else 0) else 0 := by
    by_cases hli : l = i <;> simp [hli]
  rw [lie_wx_X, h1, h2, h3, h4]
  by_cases hrl : r = l <;> by_cases hrj : r = j <;>
    by_cases hjk : j = k <;> by_cases hli : l = i <;>
    simp [hrl, hrj, hjk, hli]

/-! ### Private Variable-Support Helpers -/

private theorem vars_pderiv_subset {F : Type*} [CommSemiring F] (i : ℕ) (p : PolyX F) :
    (MvPolynomial.pderiv i p).vars ⊆ p.vars := by
  intro k hk
  rw [MvPolynomial.mem_vars_iff_mem_support] at hk ⊢
  obtain ⟨d, hd, hkd⟩ := hk
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hp : p.coeff (d + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hd
  refine ⟨d + Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr hp, ?_⟩
  rw [Finsupp.mem_support_iff] at hkd ⊢
  exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hkd) _)

private theorem vars_smul_subset {F : Type*} [CommSemiring F] (c : F) (p : PolyX F) :
    (c • p).vars ⊆ p.vars := by
  classical
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.vars_mul (MvPolynomial.C c) p).trans ?_
  simp

private theorem vars_sub_subset {F : Type*} [CommRing F] (p q : PolyX F) :
    (p - q).vars ⊆ p.vars ∪ q.vars := by
  classical
  rw [sub_eq_add_neg, ← neg_one_smul F q]
  exact (MvPolynomial.vars_add_subset p ((-1 : F) • q)).trans
    (Finset.union_subset_union_right (vars_smul_subset (-1 : F) q))

/-! ### Subalgebras `Wn`, `WInf`, `WFin`, `glInf`, `slN`, and `slInf` -/

/-- The finite-variable Lie subalgebra $W_n(\mathbb{F}) \subseteq W_X(\mathbb{F})$ consisting of
derivations supported on the first $n$ variables `0, ..., n - 1`. -/
def Wn (F : Type*) [Field F] (n : ℕ) : LieSubalgebra F (WX F) where
  carrier :=
    {D : WX F | (∀ i ≥ n, D (MvPolynomial.X i) = 0) ∧
      (∀ i < n, (D (MvPolynomial.X i)).vars ⊆ Finset.range n)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ := by
    classical
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp [h₁.1 i hi, h₂.1 i hi]
    · simp only [add_apply]
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset (h₁.2 i hi) (h₂.2 i hi))
  smul_mem' c {D} hD := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp [hD.1 i hi]
    · simp only [smul_apply]
      exact (vars_smul_subset c _).trans (hD.2 i hi)
  lie_mem' {D₁ D₂} h₁ h₂ := by
    classical
    have hmap : ∀ {D : WX F},
        ((∀ i ≥ n, D (MvPolynomial.X i) = 0) ∧
          (∀ i < n, (D (MvPolynomial.X i)).vars ⊆ Finset.range n)) →
        ∀ {p : PolyX F}, p.vars ⊆ Finset.range n → (D p).vars ⊆ Finset.range n := by
      intro D hD p hp
      rw [wx_apply_of_vars_subset D hp]
      refine (MvPolynomial.vars_sum_subset _ _).trans ?_
      rw [Finset.biUnion_subset]
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      refine (MvPolynomial.vars_mul _ _).trans ?_
      exact Finset.union_subset ((vars_pderiv_subset j p).trans hp) (hD.2 j hjn)
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp [h₁.1 i hi, h₂.1 i hi]
    · simp only [lie_wx_X]
      exact (vars_sub_subset _ _).trans
        (Finset.union_subset (hmap h₁ (h₂.2 i hi)) (hmap h₂ (h₁.2 i hi)))

@[simp]
theorem mem_wn_iff {F : Type*} [Field F] (n : ℕ) (D : WX F) :
    D ∈ Wn F n ↔
      (∀ i ≥ n, D (MvPolynomial.X i) = 0) ∧
      (∀ i < n, (D (MvPolynomial.X i)).vars ⊆ Finset.range n) :=
  Iff.rfl

/-- The ascending chain
$W_0(\mathbb{F}) \subseteq W_1(\mathbb{F}) \subseteq \cdots$ is monotone. -/
theorem wn_mono (F : Type*) [Field F] : Monotone (Wn F) := by
  intro m n hmn D hD
  rw [mem_wn_iff] at hD ⊢
  refine ⟨fun i hi ↦ hD.1 i (le_trans hmn hi), fun i hi ↦ ?_⟩
  by_cases him : i < m
  · exact (hD.2 i him).trans (Finset.range_mono hmn)
  · rw [hD.1 i (Nat.not_lt.mp him), MvPolynomial.vars_0]
    exact Finset.empty_subset _

/-- The Lie subalgebra
$W_\infty(\mathbb{F}) = \bigcup_{n} W_n(\mathbb{F}) \subseteq W_X(\mathbb{F})$
of vector fields involving only finitely many variables. -/
def WInf (F : Type*) [Field F] : LieSubalgebra F (WX F) where
  carrier := {D : WX F | ∃ N : ℕ, ∀ i ≥ N, D (MvPolynomial.X i) = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {D₁ D₂} h₁ h₂ := by
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₂, hN₂⟩ := h₂
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    simp [hN₁ i (le_trans (le_max_left _ _) hi), hN₂ i (le_trans (le_max_right _ _) hi)]
  smul_mem' c {D} hD := by
    obtain ⟨N, hN⟩ := hD
    exact ⟨N, fun i hi ↦ by simp [hN i hi]⟩
  lie_mem' {D₁ D₂} h₁ h₂ := by
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₂, hN₂⟩ := h₂
    let N := max N₁ N₂
    let M := max N ((Finset.range N).sup fun k ↦ (D₂ (MvPolynomial.X k)).vars.sup Nat.succ)
    refine ⟨M, fun i hi ↦ ?_⟩
    have hiN : i ≥ N := le_trans (le_max_left _ _) hi
    simp only [lie_wx_X, hN₁ i (le_trans (le_max_left _ _) hiN),
      hN₂ i (le_trans (le_max_right _ _) hiN), map_zero, sub_zero]

@[simp]
theorem mem_wInf_iff {F : Type*} [Field F] {D : WX F} :
    D ∈ WInf F ↔ ∃ N : ℕ, ∀ i ≥ N, D (MvPolynomial.X i) = 0 :=
  Iff.rfl

/-- Characterization of $W_\infty(\mathbb{F})$ as the ascending union
$\bigcup_{n} W_n(\mathbb{F})$. -/
theorem wInf_eq_iSup_wn (F : Type*) [Field F] : WInf F = ⨆ n : ℕ, Wn F n := by
  apply le_antisymm
  · intro D hD
    obtain ⟨N, hN⟩ := mem_wInf_iff.mp hD
    let M := max N ((Finset.range N).sup fun i ↦ (D (MvPolynomial.X i)).vars.sup Nat.succ)
    have hDM : D ∈ Wn F M := by
      refine (mem_wn_iff M D).mpr ⟨fun i hi ↦ hN i (le_trans (le_max_left _ _) hi), fun i hi ↦ ?_⟩
      by_cases hiN : i < N
      · intro v hv
        rw [Finset.mem_range]
        have hv1 : v.succ ≤ (D (MvPolynomial.X i)).vars.sup Nat.succ :=
          Finset.le_sup (f := Nat.succ) hv
        have hv2 : (D (MvPolynomial.X i)).vars.sup Nat.succ ≤
            (Finset.range N).sup fun j ↦ (D (MvPolynomial.X j)).vars.sup Nat.succ :=
          Finset.le_sup (f := fun j ↦ (D (MvPolynomial.X j)).vars.sup Nat.succ)
            (Finset.mem_range.mpr hiN)
        exact Nat.lt_of_succ_le (hv1.trans (hv2.trans (le_max_right _ _)))
      · rw [hN i (Nat.not_lt.mp hiN), MvPolynomial.vars_0]
        exact Finset.empty_subset _
    exact le_iSup (Wn F) M hDM
  · exact iSup_le fun n D hD ↦ ⟨n, ((mem_wn_iff n D).mp hD).1⟩

/-- The intermediate Lie subalgebra $W_{\mathrm{fin}}(\mathbb{F}) \subseteq W_X(\mathbb{F})$ of
derivations $\sum_i f_i \partial/\partial x_i$ in which each variable $x_m$ occurs in only
finitely many coefficient polynomials $f_i$. -/
def WFin (F : Type*) [Field F] : LieSubalgebra F (WX F) where
  carrier := {D : WX F | ∀ m : ℕ, {i : ℕ | m ∈ (D (MvPolynomial.X i)).vars}.Finite}
  zero_mem' m := by simp
  add_mem' {D₁ D₂} h₁ h₂ m := by
    classical
    refine ((h₁ m).union (h₂ m)).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, add_apply] at hi
    have hmem := MvPolynomial.vars_add_subset (D₁ (MvPolynomial.X i)) (D₂ (MvPolynomial.X i)) hi
    exact Finset.mem_union.mp hmem
  smul_mem' c {D} hD m := by
    refine (hD m).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, smul_apply] at hi
    exact vars_smul_subset c (D (MvPolynomial.X i)) hi
  lie_mem' {D₁ D₂} h₁ h₂ m := by
    classical
    have hcomp : ∀ {E G : WX F},
        (∀ k : ℕ, {i : ℕ | k ∈ (E (MvPolynomial.X i)).vars}.Finite) →
        (∀ k : ℕ, {i : ℕ | k ∈ (G (MvPolynomial.X i)).vars}.Finite) →
        {i : ℕ | m ∈ (E (G (MvPolynomial.X i))).vars}.Finite := by
      intro E G hE hG
      refine ((hG m).union ((hE m).biUnion fun j _ ↦ hG j)).subset fun i hi ↦ ?_
      simp only [Set.mem_ofPred_eq] at hi
      rw [wx_apply E (G (MvPolynomial.X i))] at hi
      have hsum := MvPolynomial.vars_sum_subset _ _ hi
      rw [Finset.mem_biUnion] at hsum
      obtain ⟨j, hjG, hjmem⟩ := hsum
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hjmem) with hleft | hright
      · exact Or.inl (vars_pderiv_subset j (G (MvPolynomial.X i)) hleft)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hright, hjG⟩)
    refine ((hcomp h₁ h₂).union (hcomp h₂ h₁)).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, lie_wx_X] at hi
    exact Finset.mem_union.mp (vars_sub_subset _ _ hi)

@[simp]
theorem mem_wFin_iff {F : Type*} [Field F] (D : WX F) :
    D ∈ WFin F ↔ ∀ m : ℕ, {i : ℕ | m ∈ (D (MvPolynomial.X i)).vars}.Finite :=
  Iff.rfl

/-- Every derivation in $W_\infty(\mathbb{F})$ lies in $W_{\mathrm{fin}}(\mathbb{F})$. -/
theorem wInf_le_wFin (F : Type*) [Field F] : WInf F ≤ WFin F := by
  intro D hD m
  obtain ⟨N, hN⟩ := mem_wInf_iff.mp hD
  refine (Set.finite_Iio N).subset fun i hi ↦ ?_
  by_contra hiN
  rw [Set.mem_Iio, not_lt] at hiN
  simp only [Set.mem_ofPred_eq, hN i hiN, MvPolynomial.vars_0, Finset.notMem_empty] at hi

/-- $W_\infty(\mathbb{F})$ is a Lie ideal in $W_{\mathrm{fin}}(\mathbb{F})$: if
$h \in W_\infty(\mathbb{F})$ and $D \in W_{\mathrm{fin}}(\mathbb{F})$, then
$[h, D] \in W_\infty(\mathbb{F})$. -/
theorem lie_mem_wInf_of_mem_wInf_of_mem_wFin {F : Type*} [Field F] {h D : WX F}
    (hh : h ∈ WInf F) (hD : D ∈ WFin F) : ⁅h, D⁆ ∈ WInf F := by
  obtain ⟨N, hN⟩ := mem_wInf_iff.mp hh
  let S : ℕ → Finset ℕ := fun k ↦ (hD k).toFinset
  let M := max N ((Finset.range N).sup fun k ↦ (S k).sup Nat.succ)
  rw [mem_wInf_iff]
  refine ⟨M, fun i hi ↦ ?_⟩
  have hiN : i ≥ N := le_trans (le_max_left _ _) hi
  simp only [lie_wx_X, hN i hiN, map_zero, sub_zero]
  rw [wx_apply h (D (MvPolynomial.X i))]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  by_cases hkN : k < N
  · have hnotmem : k ∉ (D (MvPolynomial.X i)).vars := by
      intro hmem
      have hiS : i ∈ S k := (hD k).mem_toFinset.mpr hmem
      have h1 : i.succ ≤ (S k).sup Nat.succ := Finset.le_sup (f := Nat.succ) hiS
      have h2 : (S k).sup Nat.succ ≤ (Finset.range N).sup fun j ↦ (S j).sup Nat.succ :=
        Finset.le_sup (f := fun j ↦ (S j).sup Nat.succ) (Finset.mem_range.mpr hkN)
      exact Nat.not_lt_of_ge hi (Nat.lt_of_succ_le (h1.trans (h2.trans (le_max_right _ _))))
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotmem, zero_mul]
  · rw [hN k (Nat.not_lt.mp hkN), mul_zero]

/-! ### Embedded Linear Lie Subalgebras `glInf`, `slN`, and `slInf` -/

/-- Each coordinate partial derivative `partialOp i` lies in `WInf F`. -/
theorem partialOp_mem_wInf {F : Type*} [Field F] (i : ℕ) : partialOp (F := F) i ∈ WInf F :=
  mem_wInf_iff.mpr ⟨i + 1, fun k hk ↦ by simp [Nat.ne_of_lt hk]⟩

/-- Each elementary linear vector field `elemVec i j` lies in `WInf F`. -/
theorem elemVec_mem_wInf {F : Type*} [Field F] (i j : ℕ) : elemVec (F := F) i j ∈ WInf F :=
  mem_wInf_iff.mpr ⟨j + 1, fun k hk ↦ by simp [Nat.ne_of_gt hk]⟩

/-- Each Cartan vector field `cartanVec i j` lies in `WInf F`. -/
theorem cartanVec_mem_wInf {F : Type*} [Field F] (i j : ℕ) : cartanVec (F := F) i j ∈ WInf F :=
  (WInf F).sub_mem (elemVec_mem_wInf i i) (elemVec_mem_wInf j j)

/-- Coordinate partial derivative $\frac{\partial}{\partial x_i}$ packaged as an element of
`WInf F`. -/
noncomputable def partialOpWInf (F : Type*) [Field F] (i : ℕ) : WInf F :=
  ⟨partialOp i, partialOp_mem_wInf i⟩

@[simp]
theorem partialOpWInf_coe (F : Type*) [Field F] (i : ℕ) :
    (partialOpWInf F i : WX F) = partialOp i := by
  rw [partialOpWInf]

/-- Elementary linear vector field $x_i \frac{\partial}{\partial x_j}$ packaged as an element
of `WInf F`. -/
noncomputable def elemVecWInf (F : Type*) [Field F] (i j : ℕ) : WInf F :=
  ⟨elemVec i j, elemVec_mem_wInf i j⟩

@[simp]
theorem elemVecWInf_coe (F : Type*) [Field F] (i j : ℕ) :
    (elemVecWInf F i j : WX F) = elemVec i j := by
  rw [elemVecWInf]

/-- Cartan element $x_i \frac{\partial}{\partial x_i} - x_j \frac{\partial}{\partial x_j}$
packaged as an element of `WInf F`. -/
noncomputable def cartanVecWInf (F : Type*) [Field F] (i j : ℕ) : WInf F :=
  ⟨cartanVec i j, cartanVec_mem_wInf i j⟩

@[simp]
theorem cartanVecWInf_coe (F : Type*) [Field F] (i j : ℕ) :
    (cartanVecWInf F i j : WX F) = cartanVec i j := by
  rw [cartanVecWInf]

/-- The general linear Lie subalgebra
$\mathfrak{gl}_\infty(\mathbb{F}) \subseteq W_\infty(\mathbb{F})$
spanned by all elementary linear vector fields $x_i \partial/\partial x_j$. -/
noncomputable def glInf (F : Type*) [Field F] : LieSubalgebra F (WInf F) :=
  LieSubalgebra.lieSpan F (WInf F) (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2)

theorem glInf_eq_lieSpan (F : Type*) [Field F] :
    glInf F = LieSubalgebra.lieSpan F (WInf F) (Set.range fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2) :=
  by rw [glInf]

theorem elemVecWInf_mem_glInf (F : Type*) [Field F] (i j : ℕ) : elemVecWInf F i j ∈ glInf F :=
  LieSubalgebra.subset_lieSpan ⟨(i, j), rfl⟩

theorem cartanVecWInf_mem_glInf (F : Type*) [Field F] (i j : ℕ) :
    cartanVecWInf F i j ∈ glInf F := by
  have h : cartanVecWInf F i j = elemVecWInf F i i - elemVecWInf F j j :=
    Subtype.ext (by rw [cartanVecWInf_coe]; rfl)
  rw [h]
  exact (glInf F).sub_mem (elemVecWInf_mem_glInf F i i) (elemVecWInf_mem_glInf F j j)

private abbrev slNGens (F : Type*) [Field F] (n : ℕ) : Set (WInf F) :=
  {x : WInf F | ∃ i j : ℕ, i < n ∧ j < n ∧ i ≠ j ∧ x = elemVecWInf F i j} ∪
    {x : WInf F | ∃ i j : ℕ, i < n ∧ j < n ∧ x = cartanVecWInf F i j}

/-- The finite-rank special linear Lie subalgebra $\mathfrak{sl}_n(\mathbb{F}) \subseteq
W_\infty(\mathbb{F})$ spanned by $x_i \partial/\partial x_j$ ($i \ne j$, $i,j < n$) and
$x_i \partial/\partial x_i - x_j \partial/\partial x_j$ ($i,j < n$). -/
noncomputable def slN (F : Type*) [Field F] (n : ℕ) : LieSubalgebra F (WInf F) :=
  LieSubalgebra.lieSpan F (WInf F) (slNGens F n)

theorem slN_eq_lieSpan (F : Type*) [Field F] (n : ℕ) :
    slN F n = LieSubalgebra.lieSpan F (WInf F)
      ({x : WInf F | ∃ i j : ℕ, i < n ∧ j < n ∧ i ≠ j ∧ x = elemVecWInf F i j} ∪
        {x : WInf F | ∃ i j : ℕ, i < n ∧ j < n ∧ x = cartanVecWInf F i j}) := by
  rw [slN]

/-- The chain $\mathfrak{sl}_0(\mathbb{F}) \subseteq \mathfrak{sl}_1(\mathbb{F}) \subseteq \cdots$
is monotone. -/
theorem slN_mono (F : Type*) [Field F] : Monotone (slN F) := by
  intro m n hmn
  dsimp only [slN, LieSubalgebra.lieSpan]
  refine le_sInf fun K hK ↦ sInf_le (Set.Subset.trans ?_ hK)
  rintro x (⟨i, j, hi, hj, hij, rfl⟩ | ⟨i, j, hi, hj, rfl⟩)
  · exact Or.inl ⟨i, j, lt_of_lt_of_le hi hmn, lt_of_lt_of_le hj hmn, hij, rfl⟩
  · exact Or.inr ⟨i, j, lt_of_lt_of_le hi hmn, lt_of_lt_of_le hj hmn, rfl⟩

private theorem wx_sum_apply {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι)
    (f : ι → WX F) (p : PolyX F) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def matrixToWX (F : Type*) [Field F] (n : ℕ) :
    Matrix (Fin n) (Fin n) F →ₗ[F] WX F where
  toFun M := ∑ i : Fin n, ∑ j : Fin n, M i j • elemVec (F := F) i.1 j.1
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem matrixToWX_X {F : Type*} [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    matrixToWX F n M (MvPolynomial.X k) =
      if hk : k < n then ∑ i : Fin n, M i ⟨k, hk⟩ • MvPolynomial.X i.1 else 0 := by
  change (∑ i : Fin n, ∑ j : Fin n, M i j • elemVec (F := F) i.1 j.1) (MvPolynomial.X k) = _
  simp only [wx_sum_apply, smul_apply, elemVec_X]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
    · have hne : k ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ j.1 := fun h ↦ hk (h ▸ j.2)
    simp [hne]

private theorem matrixToWX_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (matrixToWX F n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro M hM
  rw [LinearMap.mem_ker] at hM
  ext i j
  have h1 : matrixToWX F n M (MvPolynomial.X j.1) = 0 := by rw [hM]; rfl
  simp only [matrixToWX_X, j.2, ↓reduceDIte] at h1
  have h2 := congrArg (fun p : PolyX F ↦ p.coeff (Finsupp.single i.1 1)) h1
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul,
    AddMonoidAlgebra.coeff_zero] at h2
  rw [Finset.sum_eq_single i] at h2
  · simpa using h2
  · intro i' _ hi'
    have hne : Finsupp.single i'.1 1 ≠ Finsupp.single i.1 1 :=
      fun h ↦ hi' (Fin.ext (Finsupp.single_left_inj Nat.one_ne_zero |>.mp h))
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private theorem matrixToWX_lie {F : Type*} [Field F] (n : ℕ)
    (M N : Matrix (Fin n) (Fin n) F) :
    matrixToWX F n (M * N - N * M) = ⁅matrixToWX F n M, matrixToWX F n N⁆ := by
  refine wx_ext fun k ↦ ?_
  rw [lie_wx_X]
  by_cases hk : k < n
  · simp only [matrixToWX_X, hk, ↓reduceDIte, map_sum,
      Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    simp only [Derivation.map_smul, matrixToWX_X, Fin.isLt, ↓reduceDIte,
      Finset.smul_sum, smul_smul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (M j i)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (N j i)]
  · simp only [matrixToWX_X, hk, ↓reduceDIte, map_zero, sub_self]

private theorem matrixToWX_mem_wInf {F : Type*} [Field F] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) F) : matrixToWX F n M ∈ WInf F := by
  rw [mem_wInf_iff]
  refine ⟨n, fun k hk ↦ ?_⟩
  rw [matrixToWX_X]
  split_ifs with hkn
  · exact (Nat.not_lt.mpr hk hkn).elim
  · rfl

private noncomputable def slToWInf (F : Type*) [Field F] (n : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin n) F →ₗ⁅F⁆ WInf F where
  toFun A := ⟨matrixToWX F n A.1, matrixToWX_mem_wInf n A.1⟩
  map_add' A B := Subtype.ext ((matrixToWX F n).map_add A.1 B.1)
  map_smul' c A := Subtype.ext ((matrixToWX F n).map_smul c A.1)
  map_lie' {A B} := Subtype.ext (matrixToWX_lie n A.1 B.1)

private theorem matrixToWX_single {F : Type*} [Field F] (n : ℕ) (a b : Fin n) :
    matrixToWX F n (Matrix.single a b (1 : F)) = elemVec a.1 b.1 := by
  refine wx_ext fun k ↦ ?_
  change (∑ i : Fin n, ∑ j : Fin n,
    (Matrix.single a b (1 : F)) i j • elemVec (F := F) i.1 j.1) (MvPolynomial.X k) = _
  simp only [wx_sum_apply, smul_apply, Matrix.single_apply, elemVec_X]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [hc.symm]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [hc.symm]
  · intro h; exact (h (Finset.mem_univ a)).elim

private theorem wInf_coe_sum {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → WInf F) :
    ((∑ i ∈ s, f i : WInf F) : WX F) = ∑ i ∈ s, (f i : WX F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem slToWInf_range_eq_slN (F : Type*) [Field F] (n : ℕ) :
    (slToWInf F n).range = slN F n := by
  apply le_antisymm
  · rintro _ ⟨A, rfl⟩
    have hA : (slToWInf F n) A =
        ∑ i : Fin n, ∑ j : Fin n, A.1 i j • elemVecWInf F i.1 j.1 := by
      refine Subtype.ext (wx_ext fun k ↦ ?_)
      change (∑ i : Fin n, ∑ j : Fin n, A.1 i j • elemVec (F := F) i.1 j.1) (MvPolynomial.X k) =
        ((∑ i : Fin n, ∑ j : Fin n, A.1 i j • elemVecWInf F i.1 j.1 : WInf F) : WX F)
          (MvPolynomial.X k)
      simp only [wInf_coe_sum, SetLike.val_smul, wx_sum_apply, smul_apply, elemVecWInf]
    change (slToWInf F n) A ∈ slN F n
    rw [hA]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, A.1 i j • elemVecWInf F i.1 j.1) =
        (∑ i : Fin n, A.1 i i • elemVecWInf F i.1 i.1) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, A.1 i j • elemVecWInf F i.1 j.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit]
    refine (slN F n).add_mem ?_ ?_
    · by_cases hn : n = 0
      · subst hn; simp
      · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
        let i₀ : Fin n := ⟨0, hn0⟩
        have htr : ∑ i : Fin n, A.1 i i = 0 := by
          simpa [Matrix.trace] using LinearMap.mem_ker.mp A.2
        have hdiag : (∑ i : Fin n, A.1 i i • elemVecWInf F i.1 i.1) =
            ∑ i : Fin n, A.1 i i • cartanVecWInf F i.1 i₀.1 := by
          have hsub : (∑ i : Fin n, A.1 i i • elemVecWInf F i.1 i.1) -
              (∑ i : Fin n, A.1 i i) • elemVecWInf F i₀.1 i₀.1 =
              ∑ i : Fin n, A.1 i i • (elemVecWInf F i.1 i.1 - elemVecWInf F i₀.1 i₀.1) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
          rw [htr, zero_smul, sub_zero] at hsub
          exact hsub
        rw [hdiag]
        refine (slN F n).sum_mem fun i _ ↦ (slN F n).smul_mem _ ?_
        exact LieSubalgebra.subset_lieSpan (Or.inr ⟨i.1, i₀.1, i.2, i₀.2, rfl⟩)
    · refine (slN F n).sum_mem fun i _ ↦ (slN F n).sum_mem fun j hj ↦ (slN F n).smul_mem _ ?_
      have hij : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hj).symm (Fin.ext h)
      exact LieSubalgebra.subset_lieSpan (Or.inl ⟨i.1, j.1, i.2, j.2, hij, rfl⟩)
  · rw [slN, LieSubalgebra.lieSpan_le]
    rintro x (⟨i, j, hi, hj, hij, rfl⟩ | ⟨i, j, hi, hj, rfl⟩)
    · let i' : Fin n := ⟨i, hi⟩
      let j' : Fin n := ⟨j, hj⟩
      have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.val h)
      refine ⟨LieAlgebra.SpecialLinear.single i' j' hij' (1 : F), Subtype.ext ?_⟩
      change matrixToWX F n (LieAlgebra.SpecialLinear.single i' j' hij' (1 : F)).1 = elemVec i j
      rw [LieAlgebra.SpecialLinear.val_single]
      exact matrixToWX_single n i' j'
    · let i' : Fin n := ⟨i, hi⟩
      let j' : Fin n := ⟨j, hj⟩
      refine ⟨LieAlgebra.SpecialLinear.singleSubSingle i' j' (1 : F), Subtype.ext ?_⟩
      change matrixToWX F n (LieAlgebra.SpecialLinear.singleSubSingle i' j' (1 : F)).1 =
        cartanVec i j
      rw [LieAlgebra.SpecialLinear.val_singleSubSingle, (matrixToWX F n).map_sub,
        matrixToWX_single n i' i', matrixToWX_single n j' j']
      rfl

/-- Explicit Lie algebra isomorphism between $\mathfrak{sl}_n(\mathbb{F})$ and the subalgebra
`slN F n` inside $W_\infty(\mathbb{F})$, mapping $A \mapsto \sum_{i,j} A_{ij} x_i \partial_j$. -/
noncomputable def slEquivSlN (F : Type*) [Field F] (n : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin n) F ≃ₗ⁅F⁆ slN F n :=
  ((slToWInf F n).equivRangeOfInjective fun _ _ hAB ↦
    Subtype.ext (matrixToWX_injective F n (congrArg Subtype.val hAB))).trans
    (LieEquiv.ofEq _ _ (congrArg SetLike.coe (slToWInf_range_eq_slN F n)))

theorem slEquivSlN_apply_val (F : Type*) [Field F] (n : ℕ)
    (A : LieAlgebra.SpecialLinear.sl (Fin n) F) :
    ((slEquivSlN F n A : WInf F) : WX F) =
      ∑ i : Fin n, ∑ j : Fin n, A.1 i j • elemVec i.1 j.1 := by
  change (slToWInf F n A : WX F) = _
  rfl

/-- The special linear Lie subalgebra
$\mathfrak{sl}_\infty(\mathbb{F}) = \bigcup_n \mathfrak{sl}_n(\mathbb{F})$
inside $W_\infty(\mathbb{F})$. -/
noncomputable def slInf (F : Type*) [Field F] : LieSubalgebra F (WInf F) :=
  ⨆ n : ℕ, slN F n

theorem slInf_eq_iSup_slN (F : Type*) [Field F] : slInf F = ⨆ n : ℕ, slN F n := by
  rw [slInf]

theorem slN_le_glInf (F : Type*) [Field F] (n : ℕ) : slN F n ≤ glInf F := by
  rw [slN, LieSubalgebra.lieSpan_le]
  rintro x (⟨i, j, _, _, _, rfl⟩ | ⟨i, j, _, _, rfl⟩)
  · exact elemVecWInf_mem_glInf F i j
  · exact cartanVecWInf_mem_glInf F i j

theorem slInf_le_glInf (F : Type*) [Field F] : slInf F ≤ glInf F :=
  iSup_le (slN_le_glInf F)

theorem slN_le_slInf (F : Type*) [Field F] (n : ℕ) : slN F n ≤ slInf F :=
  le_iSup (slN F) n

theorem mem_slInf_iff {F : Type*} [Field F] {x : WInf F} :
    x ∈ slInf F ↔ ∃ n : ℕ, x ∈ slN F n := by
  let U : LieSubalgebra F (WInf F) :=
    { carrier := ⋃ n : ℕ, (slN F n : Set (WInf F))
      zero_mem' := Set.mem_iUnion.mpr ⟨0, (slN F 0).zero_mem⟩
      add_mem' := fun {a b} ha hb ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max m n, (slN F (max m n)).add_mem
          (slN_mono F (le_max_left m n) hm) (slN_mono F (le_max_right m n) hn)⟩
      smul_mem' := fun c {a} ha ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨m, (slN F m).smul_mem c hm⟩
      lie_mem' := fun {a b} ha hb ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨max m n, (slN F (max m n)).lie_mem
          (slN_mono F (le_max_left m n) hm) (slN_mono F (le_max_right m n) hn)⟩ }
  have hle : slInf F ≤ U := by
    rw [slInf_eq_iSup_slN]
    exact iSup_le fun n y hy ↦ Set.mem_iUnion.mpr ⟨n, hy⟩
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ slN_le_slInf F n hn⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hle hx)
  exact ⟨n, hn⟩

theorem elemVecWInf_mem_slN {F : Type*} [Field F] {i j n : ℕ}
    (hi : i < n) (hj : j < n) (hij : i ≠ j) : elemVecWInf F i j ∈ slN F n :=
  LieSubalgebra.subset_lieSpan (Or.inl ⟨i, j, hi, hj, hij, rfl⟩)

theorem cartanVecWInf_mem_slN {F : Type*} [Field F] {i j n : ℕ}
    (hi : i < n) (hj : j < n) : cartanVecWInf F i j ∈ slN F n :=
  LieSubalgebra.subset_lieSpan (Or.inr ⟨i, j, hi, hj, rfl⟩)

theorem elemVecWInf_mem_slInf {F : Type*} [Field F] {i j : ℕ} (hij : i ≠ j) :
    elemVecWInf F i j ∈ slInf F :=
  mem_slInf_iff.mpr
    ⟨max i j + 1, elemVecWInf_mem_slN (Nat.lt_succ_of_le (le_max_left i j))
      (Nat.lt_succ_of_le (le_max_right i j)) hij⟩

theorem cartanVecWInf_mem_slInf {F : Type*} [Field F] (i j : ℕ) :
    cartanVecWInf F i j ∈ slInf F :=
  mem_slInf_iff.mpr
    ⟨max i j + 1, cartanVecWInf_mem_slN (Nat.lt_succ_of_le (le_max_left i j))
      (Nat.lt_succ_of_le (le_max_right i j))⟩

/-! ### Formal Infinite Vector Fields `Wtilde` and Module Structures -/

/-- The space $\widetilde{W} = \prod_{i \in \mathbb{N}} \widetilde{\mathbb{F}[X]}$ of formal
infinite vector fields $\sum_{i=1}^\infty f_i \frac{\partial}{\partial x_i}$. -/
abbrev Wtilde (F : Type*) := ℕ → SeriesX F

@[scoped ext]
theorem wtilde_ext {F : Type*} {w₁ w₂ : Wtilde F} (h : ∀ l, w₁ l = w₂ l) : w₁ = w₂ :=
  funext h

@[scoped simp]
theorem wtilde_zero_apply {F : Type*} [AddCommMonoid F] (l : ℕ) : (0 : Wtilde F) l = 0 :=
  rfl

@[scoped simp]
theorem wtilde_add_apply {F : Type*} [AddCommMonoid F] (w₁ w₂ : Wtilde F) (l : ℕ) :
    (w₁ + w₂) l = w₁ l + w₂ l :=
  rfl

@[scoped simp]
theorem wtilde_sub_apply {F : Type*} [AddCommGroup F] (w₁ w₂ : Wtilde F) (l : ℕ) :
    (w₁ - w₂) l = w₁ l - w₂ l :=
  rfl

@[scoped simp]
theorem wtilde_neg_apply {F : Type*} [AddCommGroup F] (w : Wtilde F) (l : ℕ) : (-w) l = -w l :=
  rfl

@[scoped simp]
theorem wtilde_smul_apply {F : Type*} [Semiring F] (c : F) (w : Wtilde F) (l : ℕ) :
    (c • w) l = c • w l :=
  rfl

/-- Commutativity of formal partial derivatives on `SeriesX F`. -/
theorem mvPowerSeries_pderiv_comm {F : Type*} [CommSemiring F] (i j : ℕ) (f : SeriesX F) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  ext d
  simp only [MvPowerSeries.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, add_zero]
    rw [add_right_comm d (Finsupp.single j 1) (Finsupp.single i 1)]
    ring

private theorem exists_mem_wn_of_mem_wInf {F : Type*} [Field F] {D : WX F} (hD : D ∈ WInf F) :
    ∃ n : ℕ, D ∈ Wn F n := by
  obtain ⟨N, hN⟩ := mem_wInf_iff.mp hD
  let M := max N ((Finset.range N).sup fun i ↦ (D (MvPolynomial.X i)).vars.sup Nat.succ)
  refine ⟨M, (mem_wn_iff M D).mpr ⟨fun i hi ↦ hN i (le_trans (le_max_left _ _) hi), fun i hi ↦ ?_⟩⟩
  by_cases hiN : i < N
  · intro v hv
    rw [Finset.mem_range]
    have hv1 : v.succ ≤ (D (MvPolynomial.X i)).vars.sup Nat.succ :=
      Finset.le_sup (f := Nat.succ) hv
    have hv2 : (D (MvPolynomial.X i)).vars.sup Nat.succ ≤
        (Finset.range N).sup fun j ↦ (D (MvPolynomial.X j)).vars.sup Nat.succ :=
      Finset.le_sup (f := fun j ↦ (D (MvPolynomial.X j)).vars.sup Nat.succ)
        (Finset.mem_range.mpr hiN)
    exact Nat.lt_of_succ_le (hv1.trans (hv2.trans (le_max_right _ _)))
  · rw [hN i (Nat.not_lt.mp hiN), MvPolynomial.vars_0]
    exact Finset.empty_subset _

private noncomputable def wnBound {F : Type*} [Field F] (h : WInf F) : ℕ := by
  classical
  exact Nat.find (exists_mem_wn_of_mem_wInf h.2)

private theorem mem_wn_wnBound {F : Type*} [Field F] (h : WInf F) :
    (h : WX F) ∈ Wn F (wnBound h) := by
  classical
  exact Nat.find_spec (exists_mem_wn_of_mem_wInf h.2)

/-- Action bracket of $h \in W_\infty(\mathbb{F})$ on $w \in \widetilde{W}$. -/
noncomputable def wInfWtildeBracket {F : Type*} [Field F] (h : WInf F) (w : Wtilde F) :
    Wtilde F :=
  fun l ↦
    (∑ i ∈ Finset.range (wnBound h),
      ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
    (∑ i ∈ Finset.range (wnBound h),
      w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F))

private theorem wInfWtildeBracket_eq_of_bounds {F : Type*} [Field F] (h : WInf F) (w : Wtilde F)
    (l N : ℕ) (hN₁ : ∀ i ≥ N, (h : WX F) (MvPolynomial.X i) = 0)
    (hN₂ : ∀ i ≥ N, MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l)) = 0) :
    wInfWtildeBracket h w l =
      (∑ i ∈ Finset.range N,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
  let M := max (wnBound h) N
  have hb := (mem_wn_iff (wnBound h) (h : WX F)).mp (mem_wn_wnBound h)
  have hb₂ : ∀ i ≥ wnBound h, MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l)) = 0 := by
    intro i hi
    by_cases hl : l < wnBound h
    · exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦
        Nat.not_lt_of_ge hi (Finset.mem_range.mp (hb.2 l hl hmem))
    · rw [hb.1 l (Nat.not_lt.mp hl), map_zero]
  have hM_left :
      (∑ i ∈ Finset.range (wnBound h),
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range (wnBound h),
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) =
      (∑ i ∈ Finset.range M,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range M,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
    congr 1
    · refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      simp [hb.1 i hi]
    · refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      simp [hb₂ i hi]
  have hM_right :
      (∑ i ∈ Finset.range N,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) =
      (∑ i ∈ Finset.range M,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range M,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
    congr 1
    · refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      simp [hN₁ i hi]
    · refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      simp [hN₂ i hi]
  exact hM_left.trans hM_right.symm

private theorem wInfWtildeBracket_eq_of_mem_wn {F : Type*} [Field F] (h : WInf F) (w : Wtilde F)
    (l N : ℕ) (hh : (h : WX F) ∈ Wn F N) :
    wInfWtildeBracket h w l =
      (∑ i ∈ Finset.range N,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
  have hN := (mem_wn_iff N (h : WX F)).mp hh
  refine wInfWtildeBracket_eq_of_bounds h w l N hN.1 fun i hi ↦ ?_
  by_cases hl : l < N
  · exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦
      Nat.not_lt_of_ge hi (Finset.mem_range.mp (hN.2 l hl hmem))
  · rw [hN.1 l (Nat.not_lt.mp hl), map_zero]

private theorem poly_coe_sub {F : Type*} [CommRing F] (p q : PolyX F) :
    ((p - q : PolyX F) : SeriesX F) = (p : SeriesX F) - (q : SeriesX F) := by
  rw [sub_eq_add_neg, ← neg_one_smul F q, MvPolynomial.coe_add, MvPolynomial.coe_smul,
    neg_one_smul, ← sub_eq_add_neg]

private theorem poly_coe_sum {F : Type*} [CommSemiring F] {ι : Type*} (s : Finset ι)
    (f : ι → PolyX F) :
    ((∑ i ∈ s, f i : PolyX F) : SeriesX F) = ∑ i ∈ s, (f i : SeriesX F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.coe_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coe_add, ih]

/-- Jacobi / Leibniz identity for the action of `WInf F` on `Wtilde F`. -/
theorem wInfWtildeBracket_leibniz {F : Type*} [Field F] (h₁ h₂ : WInf F) (w : Wtilde F) :
    wInfWtildeBracket h₁ (wInfWtildeBracket h₂ w) =
      wInfWtildeBracket ⁅h₁, h₂⁆ w + wInfWtildeBracket h₂ (wInfWtildeBracket h₁ w) := by
  refine wtilde_ext fun l ↦ ?_
  rw [wtilde_add_apply]
  let N := max (wnBound h₁) (wnBound h₂)
  have hh₁ : (h₁ : WX F) ∈ Wn F N := wn_mono F (le_max_left _ _) (mem_wn_wnBound h₁)
  have hh₂ : (h₂ : WX F) ∈ Wn F N := wn_mono F (le_max_right _ _) (mem_wn_wnBound h₂)
  have hh₁₂ : ((⁅h₁, h₂⁆ : WInf F) : WX F) ∈ Wn F N := (Wn F N).lie_mem hh₁ hh₂
  have hvars₁ : ∀ k, (((h₁ : WX F) (MvPolynomial.X k))).vars ⊆ Finset.range N := by
    intro k
    by_cases hk : k < N
    · exact ((mem_wn_iff N _).mp hh₁).2 k hk
    · rw [((mem_wn_iff N _).mp hh₁).1 k (Nat.not_lt.mp hk), MvPolynomial.vars_0]
      exact Finset.empty_subset _
  have hvars₂ : ∀ k, (((h₂ : WX F) (MvPolynomial.X k))).vars ⊆ Finset.range N := by
    intro k
    by_cases hk : k < N
    · exact ((mem_wn_iff N _).mp hh₂).2 k hk
    · rw [((mem_wn_iff N _).mp hh₂).1 k (Nat.not_lt.mp hk), MvPolynomial.vars_0]
      exact Finset.empty_subset _
  have heval₁ : ∀ k, (((h₁ : WX F) ((h₂ : WX F) (MvPolynomial.X k))) : SeriesX F) =
      ∑ i ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X i) : SeriesX F) *
          MvPowerSeries.pderiv i (((h₂ : WX F) (MvPolynomial.X k)) : SeriesX F) := by
    intro k
    rw [wx_apply_of_vars_subset (h₁ : WX F) (hvars₂ k), poly_coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coe_mul, MvPowerSeries.pderiv_coe, mul_comm]
  have heval₂ : ∀ k, (((h₂ : WX F) ((h₁ : WX F) (MvPolynomial.X k))) : SeriesX F) =
      ∑ i ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X i) : SeriesX F) *
          MvPowerSeries.pderiv i (((h₁ : WX F) (MvPolynomial.X k)) : SeriesX F) := by
    intro k
    rw [wx_apply_of_vars_subset (h₂ : WX F) (hvars₁ k), poly_coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coe_mul, MvPowerSeries.pderiv_coe, mul_comm]
  have hpderiv₁ : ∀ j,
      ((MvPolynomial.pderiv j ((h₁ : WX F) ((h₂ : WX F) (MvPolynomial.X l)))) : SeriesX F) =
        ∑ i ∈ Finset.range N,
          (((h₁ : WX F) (MvPolynomial.X i) : SeriesX F) *
              MvPowerSeries.pderiv i
                ((MvPolynomial.pderiv j ((h₂ : WX F) (MvPolynomial.X l))) : SeriesX F) +
            ((MvPolynomial.pderiv j ((h₁ : WX F) (MvPolynomial.X i))) : SeriesX F) *
              MvPowerSeries.pderiv i (((h₂ : WX F) (MvPolynomial.X l)) : SeriesX F)) := by
    intro j
    rw [← MvPowerSeries.pderiv_coe, heval₁ l, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(MvPowerSeries.pderiv j).leibniz, smul_eq_mul, smul_eq_mul]
    simp only [MvPowerSeries.pderiv_coe]
    rw [MvPolynomial.pderiv_comm j i]
    ring
  have hpderiv₂ : ∀ j,
      ((MvPolynomial.pderiv j ((h₂ : WX F) ((h₁ : WX F) (MvPolynomial.X l)))) : SeriesX F) =
        ∑ i ∈ Finset.range N,
          (((h₂ : WX F) (MvPolynomial.X i) : SeriesX F) *
              MvPowerSeries.pderiv i
                ((MvPolynomial.pderiv j ((h₁ : WX F) (MvPolynomial.X l))) : SeriesX F) +
            ((MvPolynomial.pderiv j ((h₂ : WX F) (MvPolynomial.X i))) : SeriesX F) *
              MvPowerSeries.pderiv i (((h₁ : WX F) (MvPolynomial.X l)) : SeriesX F)) := by
    intro j
    rw [← MvPowerSeries.pderiv_coe, heval₂ l, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(MvPowerSeries.pderiv j).leibniz, smul_eq_mul, smul_eq_mul]
    simp only [MvPowerSeries.pderiv_coe]
    rw [MvPolynomial.pderiv_comm j i]
    ring
  have hw₁ : ∀ i, wInfWtildeBracket h₁ w i =
      (∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X j) : SeriesX F) * MvPowerSeries.pderiv j (w i)) -
      (∑ j ∈ Finset.range N,
        w j * ((MvPolynomial.pderiv j ((h₁ : WX F) (MvPolynomial.X i))) : SeriesX F)) :=
    fun i ↦ wInfWtildeBracket_eq_of_mem_wn h₁ w i N hh₁
  have hw₂ : ∀ i, wInfWtildeBracket h₂ w i =
      (∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X j) : SeriesX F) * MvPowerSeries.pderiv j (w i)) -
      (∑ j ∈ Finset.range N,
        w j * ((MvPolynomial.pderiv j ((h₂ : WX F) (MvPolynomial.X i))) : SeriesX F)) :=
    fun i ↦ wInfWtildeBracket_eq_of_mem_wn h₂ w i N hh₂
  rw [wInfWtildeBracket_eq_of_mem_wn h₁ (wInfWtildeBracket h₂ w) l N hh₁,
    wInfWtildeBracket_eq_of_mem_wn h₂ (wInfWtildeBracket h₁ w) l N hh₂,
    wInfWtildeBracket_eq_of_mem_wn ⁅h₁, h₂⁆ w l N hh₁₂]
  simp only [hw₁, hw₂, map_sub, map_sum, (MvPowerSeries.pderiv _).leibniz, smul_eq_mul,
    mul_sub, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, LieSubalgebra.coe_bracket, lie_wx_X, poly_coe_sub,
    heval₁, heval₂, hpderiv₁, hpderiv₂]
  simp only [← mul_assoc]
  have h1 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X i) : SeriesX F) *
          ((h₂ : WX F) (MvPolynomial.X j) : SeriesX F) *
            MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (w l))) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X i) : SeriesX F) *
          ((h₁ : WX F) (MvPolynomial.X j) : SeriesX F) *
            MvPowerSeries.pderiv i (MvPowerSeries.pderiv j (w l))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mvPowerSeries_pderiv_comm j i]
    ring
  have h2 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X i) : SeriesX F) *
          MvPowerSeries.pderiv j (w l) *
          MvPowerSeries.pderiv i (((h₂ : WX F) (MvPolynomial.X j)) : SeriesX F)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X j) : SeriesX F) *
          MvPowerSeries.pderiv j (((h₂ : WX F) (MvPolynomial.X i)) : SeriesX F) *
          MvPowerSeries.pderiv i (w l)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X i) : SeriesX F) *
          MvPowerSeries.pderiv j (w l) *
          MvPowerSeries.pderiv i (((h₁ : WX F) (MvPolynomial.X j)) : SeriesX F)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X j) : SeriesX F) *
          MvPowerSeries.pderiv j (((h₁ : WX F) (MvPolynomial.X i)) : SeriesX F) *
          MvPowerSeries.pderiv i (w l)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h4 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X i) : SeriesX F) * w j *
          MvPowerSeries.pderiv i
            ((MvPolynomial.pderiv j ((h₂ : WX F) (MvPolynomial.X l))) : SeriesX F)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        w i * ((h₁ : WX F) (MvPolynomial.X j) : SeriesX F) *
          MvPowerSeries.pderiv j
            ((MvPolynomial.pderiv i ((h₂ : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h5 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X i) : SeriesX F) * w j *
          MvPowerSeries.pderiv i
            ((MvPolynomial.pderiv j ((h₁ : WX F) (MvPolynomial.X l))) : SeriesX F)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        w i * ((h₂ : WX F) (MvPolynomial.X j) : SeriesX F) *
          MvPowerSeries.pderiv j
            ((MvPolynomial.pderiv i ((h₁ : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h6 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X i) : SeriesX F) *
          ((MvPolynomial.pderiv j ((h₂ : WX F) (MvPolynomial.X l))) : SeriesX F) *
          MvPowerSeries.pderiv i (w j)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₁ : WX F) (MvPolynomial.X j) : SeriesX F) * MvPowerSeries.pderiv j (w i) *
          ((MvPolynomial.pderiv i ((h₂ : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h7 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X i) : SeriesX F) *
          ((MvPolynomial.pderiv j ((h₁ : WX F) (MvPolynomial.X l))) : SeriesX F) *
          MvPowerSeries.pderiv i (w j)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((h₂ : WX F) (MvPolynomial.X j) : SeriesX F) * MvPowerSeries.pderiv j (w i) *
          ((MvPolynomial.pderiv i ((h₁ : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h8 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        w j * ((MvPolynomial.pderiv j ((h₂ : WX F) (MvPolynomial.X i))) : SeriesX F) *
          ((MvPolynomial.pderiv i ((h₁ : WX F) (MvPolynomial.X l))) : SeriesX F)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h₂ : WX F) (MvPolynomial.X j))) : SeriesX F) *
          MvPowerSeries.pderiv j (((h₁ : WX F) (MvPolynomial.X l)) : SeriesX F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPowerSeries.pderiv_coe]
  have h9 :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        w j * ((MvPolynomial.pderiv j ((h₁ : WX F) (MvPolynomial.X i))) : SeriesX F) *
          ((MvPolynomial.pderiv i ((h₂ : WX F) (MvPolynomial.X l))) : SeriesX F)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h₁ : WX F) (MvPolynomial.X j))) : SeriesX F) *
          MvPowerSeries.pderiv j (((h₂ : WX F) (MvPolynomial.X l)) : SeriesX F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPowerSeries.pderiv_coe]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  abel

noncomputable instance instBracketWInfWtilde (F : Type*) [Field F] : Bracket (WInf F) (Wtilde F) :=
  ⟨wInfWtildeBracket⟩

noncomputable instance instLieRingModuleWInfWtilde (F : Type*) [Field F] :
    LieRingModule (WInf F) (Wtilde F) where
  add_lie h₁ h₂ w := by
    refine wtilde_ext fun l ↦ ?_
    let N := max (wnBound h₁) (wnBound h₂)
    have hh₁ : (h₁ : WX F) ∈ Wn F N := wn_mono F (le_max_left _ _) (mem_wn_wnBound h₁)
    have hh₂ : (h₂ : WX F) ∈ Wn F N := wn_mono F (le_max_right _ _) (mem_wn_wnBound h₂)
    have hh₁₂ : ((h₁ + h₂ : WInf F) : WX F) ∈ Wn F N := (Wn F N).add_mem hh₁ hh₂
    change wInfWtildeBracket (h₁ + h₂) w l = (wInfWtildeBracket h₁ w + wInfWtildeBracket h₂ w) l
    rw [wtilde_add_apply, wInfWtildeBracket_eq_of_mem_wn (h₁ + h₂) w l N hh₁₂,
      wInfWtildeBracket_eq_of_mem_wn h₁ w l N hh₁,
      wInfWtildeBracket_eq_of_mem_wn h₂ w l N hh₂]
    have hcoe : ((h₁ + h₂ : WInf F) : WX F) = (h₁ : WX F) + (h₂ : WX F) := rfl
    rw [hcoe]
    simp only [add_apply, MvPolynomial.coe_add, map_add, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  lie_add h w₁ w₂ := by
    refine wtilde_ext fun l ↦ ?_
    change wInfWtildeBracket h (w₁ + w₂) l = (wInfWtildeBracket h w₁ + wInfWtildeBracket h w₂) l
    simp only [wInfWtildeBracket, wtilde_add_apply, map_add, add_mul, mul_add]
    simp only [Finset.sum_add_distrib]
    abel
  leibniz_lie h₁ h₂ w := wInfWtildeBracket_leibniz h₁ h₂ w

noncomputable instance instLieModuleWInfWtilde (F : Type*) [Field F] :
    LieModule F (WInf F) (Wtilde F) where
  smul_lie c h w := by
    refine wtilde_ext fun l ↦ ?_
    let N := wnBound h
    have hh : (h : WX F) ∈ Wn F N := mem_wn_wnBound h
    have hch : ((c • h : WInf F) : WX F) ∈ Wn F N := (Wn F N).smul_mem c hh
    change wInfWtildeBracket (c • h) w l = (c • wInfWtildeBracket h w) l
    rw [wtilde_smul_apply, wInfWtildeBracket_eq_of_mem_wn (c • h) w l N hch,
      wInfWtildeBracket_eq_of_mem_wn h w l N hh]
    have hcoe : ((c • h : WInf F) : WX F) = c • (h : WX F) := rfl
    rw [hcoe]
    have h1 : ∀ x, (((c • (h : WX F)) (MvPolynomial.X x)) : SeriesX F) =
        c • (((h : WX F) (MvPolynomial.X x)) : SeriesX F) := by
      intro x
      rw [smul_apply, MvPolynomial.coe_smul]
    have h2 : ∀ x, ((MvPolynomial.pderiv x ((c • (h : WX F)) (MvPolynomial.X l))) : SeriesX F) =
        c • ((MvPolynomial.pderiv x ((h : WX F) (MvPolynomial.X l))) : SeriesX F) := by
      intro x
      rw [smul_apply, Derivation.map_smul, MvPolynomial.coe_smul]
    simp only [h1, h2, Algebra.smul_def, Finset.mul_sum, mul_sub]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_smul c h w := by
    refine wtilde_ext fun l ↦ ?_
    change wInfWtildeBracket h (c • w) l = (c • wInfWtildeBracket h w) l
    simp only [wInfWtildeBracket, wtilde_smul_apply, Derivation.map_smul]
    simp only [Algebra.smul_def, Finset.mul_sum, mul_sub]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate formula for the action of `h : WInf F` on `w : Wtilde F` (equation (1) / line 127),
valid for any cutoff `N` above the variables occurring in `h` and `h (X l)`. -/
theorem lie_wInf_wtilde_apply {F : Type*} [Field F] (h : WInf F) (w : Wtilde F) (l N : ℕ)
    (hN₁ : ∀ i ≥ N, (h : WX F) (MvPolynomial.X i) = 0)
    (hN₂ : ∀ i ≥ N, MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l)) = 0) :
    ⁅h, w⁆ l =
      (∑ i ∈ Finset.range N,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
  change wInfWtildeBracket h w l = _
  exact wInfWtildeBracket_eq_of_bounds h w l N hN₁ hN₂

/-- Coordinate formula for `⁅h, w⁆ l` when `(h : WX F) ∈ Wn F N`. -/
theorem lie_wInf_wtilde_apply_of_mem_wn {F : Type*} [Field F] (h : WInf F) (w : Wtilde F)
    (l N : ℕ) (hh : (h : WX F) ∈ Wn F N) :
    ⁅h, w⁆ l =
      (∑ i ∈ Finset.range N,
        ((h : WX F) (MvPolynomial.X i) : SeriesX F) * MvPowerSeries.pderiv i (w l)) -
      (∑ i ∈ Finset.range N,
        w i * ((MvPolynomial.pderiv i ((h : WX F) (MvPolynomial.X l))) : SeriesX F)) := by
  change wInfWtildeBracket h w l = _
  exact wInfWtildeBracket_eq_of_mem_wn h w l N hh

/-- The action of `slInf F` on `Wtilde F` agrees with the ambient `WInf F`-action. -/
theorem lie_slInf_wtilde_eq {F : Type*} [Field F] (h : slInf F) (w : Wtilde F) :
    ⁅h, w⁆ = ⁅(h : WInf F), w⁆ :=
  LieSubalgebra.coe_bracket_of_module (L' := slInf F) h w

/-- The action of `slN F n` on `Wtilde F` agrees with the ambient `WInf F`-action. -/
theorem lie_slN_wtilde_eq {F : Type*} [Field F] (n : ℕ) (h : slN F n) (w : Wtilde F) :
    ⁅h, w⁆ = ⁅(h : WInf F), w⁆ :=
  LieSubalgebra.coe_bracket_of_module (L' := slN F n) h w

/-! ### Canonical Embedding `toWtilde`, Subspaces `WtildeX` and `WtildeFin`, and `eulerVec` -/

/-- The canonical $F$-linear embedding $W_X(\mathbb{F}) \hookrightarrow \widetilde{W}$ sending
$\sum_i f_i \partial/\partial x_i$ to $(f_i)_{i \in \mathbb{N}}$. -/
noncomputable def toWtilde (F : Type*) [Field F] : WX F →ₗ[F] Wtilde F where
  toFun D i := (D (MvPolynomial.X i) : SeriesX F)
  map_add' D₁ D₂ := by
    refine wtilde_ext fun i ↦ ?_
    simp
  map_smul' c D := by
    refine wtilde_ext fun i ↦ ?_
    simp

@[simp]
theorem toWtilde_apply {F : Type*} [Field F] (D : WX F) (i : ℕ) :
    toWtilde F D i = (D (MvPolynomial.X i) : SeriesX F) := by
  rw [toWtilde]
  rfl

theorem toWtilde_injective (F : Type*) [Field F] : Function.Injective (toWtilde F) := by
  intro D₁ D₂ h
  refine wx_ext fun i ↦ ?_
  have hi := congrFun h i
  simp only [toWtilde_apply, MvPolynomial.coe_inj] at hi
  exact hi

/-- Equivariance of `toWtilde F` with respect to the adjoint action of `WInf F`. -/
theorem toWtilde_lie {F : Type*} [Field F] (h : WInf F) (D : WX F) :
    toWtilde F ⁅(h : WX F), D⁆ = ⁅h, toWtilde F D⁆ := by
  refine wtilde_ext fun l ↦ ?_
  let N := max (wnBound h) ((D (MvPolynomial.X l)).vars.sup Nat.succ)
  have hh : (h : WX F) ∈ Wn F N := wn_mono F (le_max_left _ _) (mem_wn_wnBound h)
  have hDl : (D (MvPolynomial.X l)).vars ⊆ Finset.range N := by
    intro v hv
    rw [Finset.mem_range]
    have hv1 : v.succ ≤ (D (MvPolynomial.X l)).vars.sup Nat.succ :=
      Finset.le_sup (f := Nat.succ) hv
    exact Nat.lt_of_succ_le (hv1.trans (le_max_right _ _))
  have hhl : ((h : WX F) (MvPolynomial.X l)).vars ⊆ Finset.range N := by
    by_cases hlN : l < N
    · exact ((mem_wn_iff N _).mp hh).2 l hlN
    · rw [((mem_wn_iff N _).mp hh).1 l (Nat.not_lt.mp hlN), MvPolynomial.vars_0]
      exact Finset.empty_subset _
  rw [lie_wInf_wtilde_apply_of_mem_wn h (toWtilde F D) l N hh]
  simp only [toWtilde_apply, lie_wx_X, poly_coe_sub]
  congr 1
  · rw [wx_apply_of_vars_subset (h : WX F) hDl, poly_coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coe_mul, MvPowerSeries.pderiv_coe, mul_comm]
  · rw [wx_apply_of_vars_subset D hhl, poly_coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.coe_mul, mul_comm]

/-- The image of $W_X(\mathbb{F})$ inside $\widetilde{W}$. -/
noncomputable def WtildeX (F : Type*) [Field F] : Submodule F (Wtilde F) :=
  LinearMap.range (toWtilde F)

@[simp]
theorem mem_wtildeX_iff {F : Type*} [Field F] (w : Wtilde F) :
    w ∈ WtildeX F ↔ ∃ D : WX F, toWtilde F D = w :=
  Iff.rfl

/-- The image of $W_{\mathrm{fin}}(\mathbb{F})$ inside $\widetilde{W}$. -/
noncomputable def WtildeFin (F : Type*) [Field F] : Submodule F (Wtilde F) :=
  LinearMap.range ((toWtilde F).comp (WFin F).toSubmodule.subtype)

@[simp]
theorem mem_wtildeFin_iff {F : Type*} [Field F] (w : Wtilde F) :
    w ∈ WtildeFin F ↔ ∃ D ∈ WFin F, toWtilde F D = w := by
  simp [WtildeFin]

theorem wtildeFin_le_wtildeX (F : Type*) [Field F] : WtildeFin F ≤ WtildeX F := by
  rintro w hw
  obtain ⟨D, _, rfl⟩ := (mem_wtildeFin_iff w).mp hw
  exact ⟨D, rfl⟩

/-- `WtildeX F` viewed as a `WInf F`-Lie submodule of `Wtilde F`. -/
noncomputable def WtildeXLieSubmodule (F : Type*) [Field F] :
    LieSubmodule F (WInf F) (Wtilde F) where
  toSubmodule := WtildeX F
  lie_mem {h w} hw := by
    obtain ⟨D, rfl⟩ := (mem_wtildeX_iff w).mp hw
    rw [← toWtilde_lie]
    exact ⟨⁅(h : WX F), D⁆, rfl⟩

theorem wtildeXLieSubmodule_toSubmodule (F : Type*) [Field F] :
    (WtildeXLieSubmodule F).toSubmodule = WtildeX F := by
  rw [WtildeXLieSubmodule]

@[simp]
theorem mem_wtildeXLieSubmodule_iff {F : Type*} [Field F] (w : Wtilde F) :
    w ∈ WtildeXLieSubmodule F ↔ w ∈ WtildeX F :=
  Iff.rfl

/-- `WtildeFin F` viewed as a `WInf F`-Lie submodule of `Wtilde F`. -/
noncomputable def WtildeFinLieSubmodule (F : Type*) [Field F] :
    LieSubmodule F (WInf F) (Wtilde F) where
  toSubmodule := WtildeFin F
  lie_mem {h w} hw := by
    obtain ⟨D, hD, rfl⟩ := (mem_wtildeFin_iff w).mp hw
    rw [← toWtilde_lie]
    refine (mem_wtildeFin_iff _).mpr ⟨⁅(h : WX F), D⁆, ?_, rfl⟩
    exact wInf_le_wFin F (lie_mem_wInf_of_mem_wInf_of_mem_wFin h.2 hD)

theorem wtildeFinLieSubmodule_toSubmodule (F : Type*) [Field F] :
    (WtildeFinLieSubmodule F).toSubmodule = WtildeFin F := by
  rw [WtildeFinLieSubmodule]

@[simp]
theorem mem_wtildeFinLieSubmodule_iff {F : Type*} [Field F] (w : Wtilde F) :
    w ∈ WtildeFinLieSubmodule F ↔ w ∈ WtildeFin F :=
  Iff.rfl

/-- The formal Euler vector field $\sum_{i=1}^\infty x_i \frac{\partial}{\partial x_i} \in
\widetilde{W}$. -/
noncomputable def eulerVec (F : Type*) [CommRing F] : Wtilde F :=
  fun i ↦ MvPowerSeries.X i

@[simp]
theorem eulerVec_apply {F : Type*} [CommRing F] (i : ℕ) :
    eulerVec F i = MvPowerSeries.X i := by
  rw [eulerVec]

/-- The Euler vector field belongs to `WtildeFin F`. -/
theorem eulerVec_mem_wtildeFin (F : Type*) [Field F] : eulerVec F ∈ WtildeFin F := by
  refine (mem_wtildeFin_iff (eulerVec F)).mpr ⟨mkWX MvPolynomial.X, ?_, ?_⟩
  · rw [mem_wFin_iff]
    intro m
    refine (Set.finite_singleton m).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, mkWX_X, MvPolynomial.vars_X, Finset.mem_singleton] at hi
    exact hi.symm
  · refine wtilde_ext fun i ↦ ?_
    simp

/-! ### Fundamental Commutator Formulas -/

/-- Action of $\partial/\partial x_i$ on $w \in \widetilde{W}$:
$[\partial/\partial x_i, \sum_l f_l \partial_l]_l = \partial f_l / \partial x_i$. -/
@[simp]
theorem lie_partialOp_wtilde_apply {F : Type*} [Field F] (i : ℕ) (w : Wtilde F) (l : ℕ) :
    ⁅(⟨partialOp i, partialOp_mem_wInf i⟩ : WInf F), w⁆ l = MvPowerSeries.pderiv i (w l) := by
  rw [lie_wInf_wtilde_apply _ w l (i + 1)
    (fun k hk ↦ by simp [Nat.ne_of_lt hk])
    (fun k _ ↦ by
      simp only [partialOp_X]
      split_ifs <;> simp)]
  have h1 :
      (∑ k ∈ Finset.range (i + 1),
        (partialOp (F := F) i (MvPolynomial.X k) : SeriesX F) * MvPowerSeries.pderiv k (w l)) =
      MvPowerSeries.pderiv i (w l) := by
    refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_)
      (fun h ↦ (h (Finset.self_mem_range_succ i)).elim)).trans ?_
    · simp [Ne.symm hk]
    · simp
  have h2 :
      (∑ k ∈ Finset.range (i + 1),
        w k * ((MvPolynomial.pderiv k (partialOp (F := F) i (MvPolynomial.X l))) :
          SeriesX F)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [partialOp_X]
    split_ifs <;> simp
  rw [h1, h2, sub_zero]

/-- Action of $x_j \frac{\partial}{\partial x_i}$ on $w \in \widetilde{W}$:
$[x_j \partial_i, \sum_l f_l \partial_l]_l =
x_j \frac{\partial f_l}{\partial x_i} - \delta_{li} f_j$. -/
@[simp]
theorem lie_elemVec_wtilde_apply {F : Type*} [Field F] (j i : ℕ) (w : Wtilde F) (l : ℕ) :
    ⁅(⟨elemVec j i, elemVec_mem_wInf j i⟩ : WInf F), w⁆ l =
      MvPowerSeries.X j * MvPowerSeries.pderiv i (w l) - (if l = i then w j else 0) := by
  let N := max j i + 1
  have hiN : i ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right j i))
  have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left j i))
  rw [lie_wInf_wtilde_apply _ w l N
    (fun k hk ↦ by
      have hki : k ≠ i := Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right j i)) hk)
      simp [hki])
    (fun k hk ↦ by
      have hkj : k ≠ j := Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left j i)) hk)
      simp only [elemVec_X]
      split_ifs with hli
      · exact MvPolynomial.pderiv_X_of_ne hkj.symm
      · simp)]
  have h1 :
      (∑ k ∈ Finset.range N,
        (elemVec (F := F) j i (MvPolynomial.X k) : SeriesX F) * MvPowerSeries.pderiv k (w l)) =
      MvPowerSeries.X j * MvPowerSeries.pderiv i (w l) := by
    refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun h ↦ (h hiN).elim)).trans ?_
    · simp [hk]
    · simp
  have h2 :
      (∑ k ∈ Finset.range N,
        w k * ((MvPolynomial.pderiv k (elemVec (F := F) j i (MvPolynomial.X l))) : SeriesX F)) =
      if l = i then w j else 0 := by
    by_cases hli : l = i
    · subst hli
      simp only [↓reduceIte, elemVec_X]
      refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_) (fun h ↦ (h hjN).elim)).trans ?_
      · simp [Ne.symm hk]
      · simp
    · simp only [hli, ↓reduceIte, elemVec_X]
      refine Finset.sum_eq_zero fun k _ ↦ by simp
  rw [h1, h2]

/-- Coordinate formula for $[w, x_j \frac{\partial}{\partial x_i}] =
-[x_j \frac{\partial}{\partial x_i}, w]$. -/
theorem neg_lie_elemVec_wtilde_apply {F : Type*} [Field F] (j i : ℕ) (w : Wtilde F) (l : ℕ) :
    (-⁅(⟨elemVec j i, elemVec_mem_wInf j i⟩ : WInf F), w⁆) l =
      (if l = i then w j else 0) - MvPowerSeries.X j * MvPowerSeries.pderiv i (w l) := by
  rw [wtilde_neg_apply, lie_elemVec_wtilde_apply, neg_sub]

/-- The $\partial / \partial x_i$-component of
$[w, x_j \frac{\partial}{\partial x_i}]$ equals
$f_j - x_j \frac{\partial f_i}{\partial x_i}$. -/
theorem neg_lie_elemVec_wtilde_apply_self {F : Type*} [Field F] (j i : ℕ) (w : Wtilde F) :
    (-⁅(⟨elemVec j i, elemVec_mem_wInf j i⟩ : WInf F), w⁆) i =
      w j - MvPowerSeries.X j * MvPowerSeries.pderiv i (w i) := by
  rw [neg_lie_elemVec_wtilde_apply]
  simp

/-- Action of $x_i \frac{\partial}{\partial x_i} - x_j \frac{\partial}{\partial x_j}$ on
$w \in \widetilde{W}$. -/
@[simp]
theorem lie_cartanVec_wtilde_apply {F : Type*} [Field F] (i j : ℕ) (w : Wtilde F) (l : ℕ) :
    ⁅(⟨cartanVec i j, cartanVec_mem_wInf i j⟩ : WInf F), w⁆ l =
      MvPowerSeries.X i * MvPowerSeries.pderiv i (w l) -
        MvPowerSeries.X j * MvPowerSeries.pderiv j (w l) -
        (if l = i then w i else 0) + (if l = j then w j else 0) := by
  have hsplit : (⟨cartanVec (F := F) i j, cartanVec_mem_wInf i j⟩ : WInf F) =
      ⟨elemVec i i, elemVec_mem_wInf i i⟩ - ⟨elemVec j j, elemVec_mem_wInf j j⟩ :=
    Subtype.ext (by dsimp only [cartanVec]; rfl)
  rw [hsplit]
  rw [sub_lie]
  simp only [wtilde_sub_apply, lie_elemVec_wtilde_apply]
  abel

/-- Coordinate formula for
$[w, x_i \frac{\partial}{\partial x_i} - x_j \frac{\partial}{\partial x_j}]$. -/
theorem neg_lie_cartanVec_wtilde_apply {F : Type*} [Field F] (i j : ℕ) (w : Wtilde F) (l : ℕ) :
    (-⁅(⟨cartanVec i j, cartanVec_mem_wInf i j⟩ : WInf F), w⁆) l =
      (if l = i then w i else 0) - (if l = j then w j else 0) +
        (MvPowerSeries.X j * MvPowerSeries.pderiv j (w l) -
          MvPowerSeries.X i * MvPowerSeries.pderiv i (w l)) := by
  rw [wtilde_neg_apply, lie_cartanVec_wtilde_apply]
  abel

end Papers.arxiv_2507_04541

end

