module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.AffineSl2Setup

/-!
# PBW Bi-Degree Invariants and Raising Action for $\widehat{\mathfrak{sl}_2}$

Formalization of the PBW bi-degree invariants
$(\mathrm{lth}_{\mathrm{f}}, \mathrm{lth}_{\mathrm{h}})$, the PBW reordering bounds, and the
action of $\mathrm{e} \otimes t^k - \phi(t^k)$ on PBW basis vectors of
$W(\widehat{\mathfrak{sl}_2}, \phi, \dot{k})$ used in Section 5 (lines 1241–1254) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Bi-Degree PBW Invariants -/

/-- Number of $\mathrm{f}$-generators in a PBW exponent vector $\alpha$. -/
@[expose] noncomputable def fLen (α : PBWMode Sl2ComplDeg →₀ ℕ) : ℕ := lthAt α Sl2ComplDeg.fDeg

/-- Number of $\mathrm{h}$-generators in a PBW exponent vector $\alpha$. -/
@[expose] noncomputable def hLen (α : PBWMode Sl2ComplDeg →₀ ℕ) : ℕ := lthAt α Sl2ComplDeg.hDeg

/-- Weighted rank $2\,\mathrm{lth}(\alpha) + \mathrm{lth}_{\mathrm{f}}(\alpha)$ strictly
decreased by every element of $\mathfrak{a}^{(\phi)}$. -/
@[expose] noncomputable def pbwRank (α : PBWMode Sl2ComplDeg →₀ ℕ) : ℕ := 2 * lth α + fLen α

theorem fLen_def (α : PBWMode Sl2ComplDeg →₀ ℕ) : fLen α = lthAt α Sl2ComplDeg.fDeg := rfl
theorem hLen_def (α : PBWMode Sl2ComplDeg →₀ ℕ) : hLen α = lthAt α Sl2ComplDeg.hDeg := rfl
theorem pbwRank_def (α : PBWMode Sl2ComplDeg →₀ ℕ) : pbwRank α = 2 * lth α + fLen α := rfl

private def wordFLen (w : List (PBWMode Sl2ComplDeg)) : ℕ := w.countP fun p ↦ decide (p.deg = .fDeg)
private def wordHLen (w : List (PBWMode Sl2ComplDeg)) : ℕ := w.countP fun p ↦ decide (p.deg = .hDeg)

@[simp] theorem fLen_zero : fLen 0 = 0 := lthAt_zero _
@[simp] theorem hLen_zero : hLen 0 = 0 := lthAt_zero _
theorem fLen_add (α β : PBWMode Sl2ComplDeg →₀ ℕ) :
    fLen (α + β) = fLen α + fLen β := lthAt_add α β _
theorem hLen_add (α β : PBWMode Sl2ComplDeg →₀ ℕ) :
    hLen (α + β) = hLen α + hLen β := lthAt_add α β _
@[simp] theorem fLen_single (p : PBWMode Sl2ComplDeg) (n : ℕ) :
    fLen (Finsupp.single p n) = if p.deg = .fDeg then n else 0 := lthAt_single p n _
@[simp] theorem hLen_single (p : PBWMode Sl2ComplDeg) (n : ℕ) :
    hLen (Finsupp.single p n) = if p.deg = .hDeg then n else 0 := lthAt_single p n _

theorem lth_eq_fLen_add_hLen (α : PBWMode Sl2ComplDeg →₀ ℕ) : lth α = fLen α + hLen α := by
  classical
  simp only [lth_def, Finsupp.degree, fLen, hLen, lthAt_def, Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by cases p.deg <;> simp

theorem le_lth (α : PBWMode Sl2ComplDeg →₀ ℕ) (p : PBWMode Sl2ComplDeg) : α p ≤ lth α := by
  by_cases hp : p ∈ α.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  · simp [Finsupp.notMem_support_iff.mp hp]

theorem le_fLen_of_fDeg {α : PBWMode Sl2ComplDeg →₀ ℕ} {p : PBWMode Sl2ComplDeg}
    (hp : p.deg = .fDeg) : α p ≤ fLen α := by
  by_cases hmem : p ∈ α.support
  · simp only [fLen, lthAt_def, Finsupp.sum]
    simpa [hp] using Finset.single_le_sum
      (f := fun q : PBWMode Sl2ComplDeg ↦
        @ite _ (q.deg = .fDeg) (Classical.propDecidable _) (α q) 0)
      (fun q _ ↦ by split_ifs <;> exact Nat.zero_le _) hmem
  · simp [Finsupp.notMem_support_iff.mp hmem]

theorem eq_zero_of_lth_eq_zero {α : PBWMode Sl2ComplDeg →₀ ℕ} (h : lth α = 0) : α = 0 := by
  ext p; have := le_lth α p; simp only [Finsupp.zero_apply]; omega

private lemma toFinsupp_cons (p : PBWMode Sl2ComplDeg) (ws : List (PBWMode Sl2ComplDeg)) :
    Multiset.toFinsupp ((p :: ws : List (PBWMode Sl2ComplDeg)) :
      Multiset (PBWMode Sl2ComplDeg)) =
      Finsupp.single p 1 + Multiset.toFinsupp (ws : Multiset (PBWMode Sl2ComplDeg)) := by
  rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
private lemma wordFLen_toFinsupp (w : List (PBWMode Sl2ComplDeg)) :
    fLen (Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg))) = wordFLen w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, wordFLen]
  | cons p ws ih =>
    simp only [toFinsupp_cons, fLen_add, fLen_single, ih, wordFLen, List.countP_cons]
    cases p.deg <;> simp [Nat.add_comm]
private lemma wordHLen_toFinsupp (w : List (PBWMode Sl2ComplDeg)) :
    hLen (Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg))) = wordHLen w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, wordHLen]
  | cons p ws ih =>
    simp only [toFinsupp_cons, hLen_add, hLen_single, ih, wordHLen, List.countP_cons]
    cases p.deg <;> simp [Nat.add_comm]
private lemma wordFLen_sort (α : PBWMode Sl2ComplDeg →₀ ℕ) :
    wordFLen (α.toMultiset.sort (· ≤ ·)) = fLen α := by
  rw [← wordFLen_toFinsupp, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
private lemma wordHLen_sort (α : PBWMode Sl2ComplDeg →₀ ℕ) :
    wordHLen (α.toMultiset.sort (· ≤ ·)) = hLen α := by
  rw [← wordHLen_toFinsupp, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
private lemma wordFLen_cons (x : PBWMode Sl2ComplDeg) (xs : List (PBWMode Sl2ComplDeg)) :
    wordFLen (x :: xs) = (if x.deg = .fDeg then 1 else 0) + wordFLen xs := by
  simp only [wordFLen, List.countP_cons]; cases x.deg <;> simp [Nat.add_comm]
private lemma wordHLen_cons (x : PBWMode Sl2ComplDeg) (xs : List (PBWMode Sl2ComplDeg)) :
    wordHLen (x :: xs) = (if x.deg = .hDeg then 1 else 0) + wordHLen xs := by
  simp only [wordHLen, List.countP_cons]; cases x.deg <;> simp [Nat.add_comm]
private lemma wordFLen_append (w₁ w₂ : List (PBWMode Sl2ComplDeg)) :
    wordFLen (w₁ ++ w₂) = wordFLen w₁ + wordFLen w₂ := List.countP_append ..
private lemma wordHLen_append (w₁ w₂ : List (PBWMode Sl2ComplDeg)) :
    wordHLen (w₁ ++ w₂) = wordHLen w₁ + wordHLen w₂ := List.countP_append ..
private lemma wordFLen_add_wordHLen (w : List (PBWMode Sl2ComplDeg)) :
    wordFLen w + wordHLen w = w.length := by
  rw [← wordFLen_toFinsupp, ← wordHLen_toFinsupp, ← lth_eq_fLen_add_hLen]
  change (Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg))).degree = w.length
  rw [← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset, Multiset.coe_card]
theorem toFinsupp_sort (α : PBWMode Sl2ComplDeg →₀ ℕ) :
    Multiset.toFinsupp ((α.toMultiset.sort (· ≤ ·) : List (PBWMode Sl2ComplDeg)) :
      Multiset (PBWMode Sl2ComplDeg)) = α := by
  rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha _ => simp [Finset.sum_insert ha]
theorem mem_support_finset_sum {ι α M : Type*} [AddCommMonoid M]
    {s : Finset ι} {f : ι → α →₀ M} {x : α} (hx : x ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, x ∈ (f i).support := by
  classical
  by_contra h; push Not at h
  rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hx
  exact hx (Finset.sum_eq_zero fun i hi ↦ Finsupp.notMem_support_iff.mp (h i hi))
theorem finsupp_eq_sub_add_single (f : PBWMode Sl2ComplDeg →₀ ℕ)
    (p : PBWMode Sl2ComplDeg) (hp : p ∈ f.support) :
    f = (f - Finsupp.single p 1) + Finsupp.single p 1 := by
  ext q; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  by_cases hpq : p = q
  · subst hpq; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp); simp; omega
  · simp [hpq]

/-! ### 2. PBW Reordering and Action of $\mathrm{e} \otimes t^k - \phi(t^k)$ -/

section AffineSl2Setup
variable (Φ : LinearMap.BilinForm ℂ Sl2) (hΦ : Φ.lieInvariant Sl2) (hΦs : Φ.IsSymm)
private abbrev Sl2WMod (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :=
  UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
private lemma iota_kCenter_comm (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) :
    UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) * u =
      u * UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) := by
  induction u using induction_ι with
  | algebraMap c =>
    exact (Algebra.commutes c (UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs))).symm
  | ι z =>
    have hmap := LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ :
        AffineSl2 Φ hΦ hΦs →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
      (kCenter Φ hΦ hΦs) z
    rw [lie_kCenter_left, map_zero, LieRing.of_associative_ring_bracket] at hmap
    exact sub_eq_zero.mp hmap.symm
  | add u₁ u₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
theorem iota_kCenter_smul_whittakerGen (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) =
      kDot • whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  have hmem := whittakerGen_mem_whittakerSpace (affineSl2Subalg Φ hΦ hΦs)
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    ⟨kCenter Φ hΦ hΦs, kCenter_mem_affineSl2Subalg Φ hΦ hΦs⟩
  rwa [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
    affineSl2WhittakerFun_apply_kCenter] at hmem
theorem iota_kCenter_smul_pbwMonomial (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u : List (PBWMode Sl2ComplDeg)) :
    UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) •
        (pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
          (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) u •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) =
      kDot • (pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
          (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) u •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) := by
  rw [← mul_smul, iota_kCenter_comm, mul_smul, iota_kCenter_smul_whittakerGen, smul_comm]
theorem shifted_eLoop_smul_whittakerGen (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (k : ℤ) :
    (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T k))) •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) = 0 := by
  have hmem := whittakerGen_mem_whittakerSpace (affineSl2Subalg Φ hΦ hΦs)
    (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) ⟨eLoop Φ hΦ hΦs k, eLoop_mem_affineSl2Subalg Φ hΦ hΦs k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
    affineSl2WhittakerFun_apply_eLoop] at hmem
  rw [sub_smul, algebraMap_smul, hmem, sub_self]
private lemma pairwise_perm_eq_sl2 {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, h => absurd h.length_eq (by simp)
  | a :: l₁, b :: l₂, hp₁, hp₂, hperm => by
    have hab : a = b := le_antisymm
      ((List.mem_cons.mp (hperm.symm.subset (List.mem_cons_self ..))).elim (fun h ↦ h ▸ le_rfl)
        ((List.pairwise_cons.mp hp₁).1 b))
      ((List.mem_cons.mp (hperm.subset (List.mem_cons_self ..))).elim (fun h ↦ h ▸ le_rfl)
        ((List.pairwise_cons.mp hp₂).1 a))
    subst hab; congr 1
    exact pairwise_perm_eq_sl2 (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
      ((List.perm_cons a).mp hperm)
private lemma pbwMonomial_pairwise_eq_pbwBasis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    {w : List (PBWMode Sl2ComplDeg)} (hw : w.Pairwise (· ≤ ·)) :
    pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
        (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) w •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) =
      affineSl2PBWBasis Φ hΦ hΦs φ kDot
        (Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg))) := by
  let α : PBWMode Sl2ComplDeg →₀ ℕ := Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg))
  have hperm : (α.toMultiset.sort (· ≤ ·)).Perm w := by
    dsimp only [α]; rw [Multiset.toFinsupp_toMultiset]
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (w : Multiset (PBWMode Sl2ComplDeg)) (· ≤ ·))
  rw [affineSl2PBWBasis_apply,
    pairwise_perm_eq_sl2 (Multiset.pairwise_sort α.toMultiset (· ≤ ·)) hw hperm]
private abbrev WordInvProp (w : List (PBWMode Sl2ComplDeg)) (β : PBWMode Sl2ComplDeg →₀ ℕ) : Prop :=
  fLen β = wordFLen w ∧ hLen β ≤ wordHLen w ∧
    (∀ m : ℤ, ⟨.hDeg, m⟩ ∈ β.support → ⟨.hDeg, m⟩ ∈ w) ∧
    (hLen β = wordHLen w → β = Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg)))
theorem eq_sum_affineSl2PBWBasis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (v : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :
    v = ∑ α ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support,
      ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v α) • affineSl2PBWBasis Φ hΦ hΦs φ kDot α :=
  eq_sum_pbwBasisVec (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
    (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs) v
private lemma repr_add (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (v₁ v₂ : Sl2WMod Φ hΦ hΦs φ kDot) :
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (v₁ + v₂) =
      (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁ +
        (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₂ := map_add _ v₁ v₂
private lemma repr_sum {ι : Type*} (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (s : Finset ι)
    (f : ι → Sl2WMod Φ hΦ hΦs φ kDot) :
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (∑ i ∈ s, f i) =
      ∑ i ∈ s, (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (f i) := map_sum _ f s
private lemma repr_smul_complex (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (v : Sl2WMod Φ hΦ hΦs φ kDot) :
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (c • v) =
      c • (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v := map_smul _ c v
private lemma uea_mul_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u₁ u₂ : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v : Sl2WMod Φ hΦ hΦs φ kDot) : (u₁ * u₂) • v = u₁ • (u₂ • v) := mul_smul u₁ u₂ v
private lemma mem_support_repr_self {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (i j : ι)
    (hj : j ∈ (b.repr (b i)).support) : j = i := by
  classical
  rw [b.repr_self, Finsupp.mem_support_iff, Finsupp.single_apply] at hj
  by_cases hij : i = j; · exact hij.symm
  · simp [hij] at hj
private noncomputable def sl2Monomial (w : List (PBWMode Sl2ComplDeg)) :
    UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs) :=
  pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
    (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) w
private lemma sl2Monomial_nil : sl2Monomial Φ hΦ hΦs [] = 1 :=
  pbwMonomial_nil ℂ (AffineSl2 Φ hΦ hΦs) _
private lemma sl2Monomial_cons (x : PBWMode Sl2ComplDeg) (xs : List (PBWMode Sl2ComplDeg)) :
    sl2Monomial Φ hΦ hΦs (x :: xs) =
      UniversalEnvelopingAlgebra.ι ℂ (affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs) *
        sl2Monomial Φ hΦ hΦs xs := pbwMonomial_cons ℂ (AffineSl2 Φ hΦ hΦs) _ x xs
private lemma sl2Monomial_append (u v : List (PBWMode Sl2ComplDeg)) :
    sl2Monomial Φ hΦ hΦs (u ++ v) = sl2Monomial Φ hΦ hΦs u * sl2Monomial Φ hΦ hΦs v :=
  pbwMonomial_append ℂ (AffineSl2 Φ hΦ hΦs) _ u v
private lemma iota_zero : UniversalEnvelopingAlgebra.ι ℂ (0 : AffineSl2 Φ hΦ hΦs) = 0 :=
  (UniversalEnvelopingAlgebra.ι ℂ).map_zero
private lemma iota_add (z₁ z₂ : AffineSl2 Φ hΦ hΦs) : UniversalEnvelopingAlgebra.ι ℂ (z₁ + z₂) =
    UniversalEnvelopingAlgebra.ι ℂ z₁ + UniversalEnvelopingAlgebra.ι ℂ z₂ :=
  (UniversalEnvelopingAlgebra.ι ℂ).map_add z₁ z₂
private lemma iota_smul (c : ℂ) (z : AffineSl2 Φ hΦ hΦs) :
    UniversalEnvelopingAlgebra.ι ℂ (c • z) = c • UniversalEnvelopingAlgebra.ι ℂ z :=
  (UniversalEnvelopingAlgebra.ι ℂ).map_smul c z
private lemma uea_add_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u₁ u₂ : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v : Sl2WMod Φ hΦ hΦs φ kDot) : (u₁ + u₂) • v = u₁ • v + u₂ • v := add_smul u₁ u₂ v
private lemma uea_c_smul_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v : Sl2WMod Φ hΦ hΦs φ kDot) : (c • u) • v = c • (u • v) := smul_assoc c u v
private lemma uea_smul_c_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v : Sl2WMod Φ hΦ hΦs φ kDot) : u • (c • v) = c • (u • v) := smul_comm u c v
private lemma iota_compl_smul_sl2Monomial (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (p : PBWMode Sl2ComplDeg) (w : List (PBWMode Sl2ComplDeg)) :
    UniversalEnvelopingAlgebra.ι ℂ (affineSl2ComplBasis Φ hΦ hΦs p : AffineSl2 Φ hΦ hΦs) •
      (sl2Monomial Φ hΦ hΦs w • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) = sl2Monomial Φ hΦ hΦs (p :: w) •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  rw [← mul_smul, ← sl2Monomial_cons]
private lemma sl2Monomial_append_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (w₁ w₂ : List (PBWMode Sl2ComplDeg)) :
    sl2Monomial Φ hΦ hΦs w₁ • (sl2Monomial Φ hΦ hΦs w₂ •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) =
      sl2Monomial Φ hΦ hΦs (w₁ ++ w₂) • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by rw [← mul_smul, ← sl2Monomial_append]
private lemma iota_kCenter_smul_sl2Monomial (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u : List (PBWMode Sl2ComplDeg)) : UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) •
      (sl2Monomial Φ hΦ hΦs u • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) = kDot • (sl2Monomial Φ hΦ hΦs u •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) :=
  iota_kCenter_smul_pbwMonomial Φ hΦ hΦs φ kDot u
private lemma iota_hLoop_smul_sl2Monomial (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (n : ℤ) (w : List (PBWMode Sl2ComplDeg)) :
    UniversalEnvelopingAlgebra.ι ℂ (hLoop Φ hΦ hΦs n) • (sl2Monomial Φ hΦ hΦs w •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)) =
      sl2Monomial Φ hΦ hΦs (⟨.hDeg, n⟩ :: w) • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  rw [← coe_affineSl2ComplBasis_hDeg, ← mul_smul, ← sl2Monomial_cons]
private lemma sl2Monomial_hLoop_sl2Monomial (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (w₁ : List (PBWMode Sl2ComplDeg)) (n : ℤ) (w₂ : List (PBWMode Sl2ComplDeg)) :
    sl2Monomial Φ hΦ hΦs w₁ • (UniversalEnvelopingAlgebra.ι ℂ (hLoop Φ hΦ hΦs n) •
        (sl2Monomial Φ hΦ hΦs w₂ • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) =
      sl2Monomial Φ hΦ hΦs (w₁ ++ ⟨.hDeg, n⟩ :: w₂) • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  rw [iota_hLoop_smul_sl2Monomial, ← mul_smul, ← sl2Monomial_append]
private lemma iota_compl_smul_affineSl2PBWBasis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (p : PBWMode Sl2ComplDeg) (μ : PBWMode Sl2ComplDeg →₀ ℕ) :
    UniversalEnvelopingAlgebra.ι ℂ (affineSl2ComplBasis Φ hΦ hΦs p : AffineSl2 Φ hΦ hΦs) •
      affineSl2PBWBasis Φ hΦ hΦs φ kDot μ = sl2Monomial Φ hΦ hΦs (p :: μ.toMultiset.sort (· ≤ ·)) •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  rw [affineSl2PBWBasis_apply, ← mul_smul]
  change (UniversalEnvelopingAlgebra.ι ℂ (affineSl2ComplBasis Φ hΦ hΦs p : AffineSl2 Φ hΦ hΦs) *
    sl2Monomial Φ hΦ hΦs (μ.toMultiset.sort (· ≤ ·))) • _ = _
  rw [← sl2Monomial_cons]
private lemma sl2Monomial_smul_affineSl2PBWBasis (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (w₁ : List (PBWMode Sl2ComplDeg)) (μ : PBWMode Sl2ComplDeg →₀ ℕ) :
    sl2Monomial Φ hΦ hΦs w₁ • affineSl2PBWBasis Φ hΦ hΦs φ kDot μ =
      sl2Monomial Φ hΦ hΦs (w₁ ++ μ.toMultiset.sort (· ≤ ·)) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) := by
  rw [affineSl2PBWBasis_apply, ← mul_smul]
  change (sl2Monomial Φ hΦ hΦs w₁ * sl2Monomial Φ hΦ hΦs (μ.toMultiset.sort (· ≤ ·))) • _ = _
  rw [← sl2Monomial_append]
private lemma mem_support_repr_congr {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} {kDot : ℂ}
    {v₁ v₂ : Sl2WMod Φ hΦ hΦs φ kDot} (hv : v₁ = v₂) {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (h : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁).support) :
    β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₂).support := hv ▸ h
private lemma repr_apply_congr {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} {kDot : ℂ}
    {v₁ v₂ : Sl2WMod Φ hΦ hΦs φ kDot} (hv : v₁ = v₂) (γ : PBWMode Sl2ComplDeg →₀ ℕ) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁) γ =
      ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₂) γ := hv ▸ rfl
private lemma uea_smul_add (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v₁ v₂ : Sl2WMod Φ hΦ hΦs φ kDot) : u • (v₁ + v₂) = u • v₁ + u • v₂ := smul_add u v₁ v₂
private lemma uea_finset_smul_sum {ι : Type*} (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) (s : Finset ι)
    (f : ι → Sl2WMod Φ hΦ hΦs φ kDot) : u • (∑ i ∈ s, f i) = ∑ i ∈ s, u • f i := Finset.smul_sum
private lemma complex_smul_uea_comm (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    (v : Sl2WMod Φ hΦ hΦs φ kDot) : c • (u • v) = u • (c • v) := smul_comm c u v
private lemma mem_support_repr_add {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} {kDot : ℂ}
    {v₁ v₂ : Sl2WMod Φ hΦ hΦs φ kDot} {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (h : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁ +
      (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₂).support) :
    β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₁).support ∨
      β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v₂).support :=
  Finset.mem_union.mp (Finsupp.support_add h)
private lemma mem_support_repr_smul {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} {kDot c : ℂ}
    {v : Sl2WMod Φ hΦ hΦs φ kDot} {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (h : β ∈ (c • (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support) :
    β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support := Finsupp.support_smul h
private lemma mem_support_repr_uea_c_smul {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} {kDot c : ℂ}
    (u : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
    {v : Sl2WMod Φ hΦ hΦs φ kDot} {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (h : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (u • (c • v))).support) :
    β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (u • v)).support := by
  rw [← complex_smul_uea_comm, repr_smul_complex] at h; exact mem_support_repr_smul Φ hΦ hΦs h
private lemma nsmul_c_smul_pbw (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (n : ℕ) (a b : ℂ)
    (β : PBWMode Sl2ComplDeg →₀ ℕ) : n • ((a * b) • affineSl2PBWBasis Φ hΦ hΦs φ kDot β) =
      a • (((n : ℂ) * b) • affineSl2PBWBasis Φ hΦ hΦs φ kDot β) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul, ← mul_smul, mul_left_comm]

private lemma word_inv_of_pairwise (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    {w : List (PBWMode Sl2ComplDeg)} (hw : w.Pairwise (· ≤ ·)) {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (sl2Monomial Φ hΦ hΦs w •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support) :
    WordInvProp w β := by
  change β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
    (pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
      (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) w •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support at hβ
  rw [pbwMonomial_pairwise_eq_pbwBasis Φ hΦ hΦs φ kDot hw] at hβ
  have hβ0 := mem_support_repr_self _ _ _ hβ; subst hβ0
  refine ⟨wordFLen_toFinsupp w, le_of_eq (wordHLen_toFinsupp w), fun m hm ↦ ?_, fun _ ↦ rfl⟩
  rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply] at hm
  exact Multiset.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hm))

private lemma sl2_zero_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (v : Sl2WMod Φ hΦ hΦs φ kDot) :
    (0 : UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs)) • v = 0 := zero_smul _ v
private lemma sl2Monomial_eq_pbwMonomial (w : List (PBWMode Sl2ComplDeg)) :
    sl2Monomial Φ hΦ hΦs w = pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
      (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) w := rfl

attribute [local irreducible] sl2Monomial

private abbrev WordSortIH (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (n : ℕ) : Prop :=
  ∀ m < n, ∀ (w : List (PBWMode Sl2ComplDeg)), w.length ≤ m →
    ∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs w •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support,
      WordInvProp w β

private lemma word_sort_swap_bracket_step (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (n : ℕ)
    (ih : WordSortIH Φ hΦ hΦs φ kDot n)
    {x y : PBWMode Sl2ComplDeg} {ys : List (PBWMode Sl2ComplDeg)}
    (hl_len : (y :: ys).length < n) (hxy : ¬ x ≤ y)
    {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ₂ : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (UniversalEnvelopingAlgebra.ι ℂ
          ⁅(affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs),
           (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ •
        (sl2Monomial Φ hΦ hΦs ys •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))).support) :
    WordInvProp (x :: y :: ys) β := by
  cases hxdeg : x.deg <;> cases hydeg : y.deg
  · have hx_eq : x = ⟨.fDeg, x.mode⟩ := PBWMode.ext hxdeg rfl
    have hy_eq : y = ⟨.fDeg, y.mode⟩ := PBWMode.ext hydeg rfl
    have hbr :
        ⁅(affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs),
         (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ = 0 := by
      rw [hx_eq, hy_eq, coe_affineSl2ComplBasis_fDeg, coe_affineSl2ComplBasis_fDeg,
        lie_fLoop_fLoop]
    have hβ₂' := mem_support_repr_congr Φ hΦ hΦs
      ((congrArg (fun z : AffineSl2 Φ hΦ hΦs ↦
        UniversalEnvelopingAlgebra.ι ℂ z •
          (sl2Monomial Φ hΦ hΦs ys •
            whittakerGen (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) hbr).trans
        (by rw [iota_zero, sl2_zero_smul Φ hΦ hΦs φ kDot _])) hβ₂
    simp at hβ₂'
  · have hx_eq : x = ⟨.fDeg, x.mode⟩ := PBWMode.ext hxdeg rfl
    have hy_eq : y = ⟨.hDeg, y.mode⟩ := PBWMode.ext hydeg rfl
    have hbr_iota :
        UniversalEnvelopingAlgebra.ι ℂ
            ⁅(affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs),
             (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ =
          (2 : ℂ) • UniversalEnvelopingAlgebra.ι ℂ
            (affineSl2ComplBasis Φ hΦ hΦs ⟨.fDeg, x.mode + y.mode⟩ : AffineSl2 Φ hΦ hΦs) := by
      rw [hx_eq, hy_eq, coe_affineSl2ComplBasis_fDeg, coe_affineSl2ComplBasis_hDeg,
        coe_affineSl2ComplBasis_fDeg, lie_fLoop_hLoop, iota_smul]
    rw [hbr_iota, uea_c_smul_smul, repr_smul_complex] at hβ₂
    have hβ₂' := mem_support_repr_congr Φ hΦ hΦs
      (iota_compl_smul_sl2Monomial Φ hΦ hΦs φ kDot ⟨.fDeg, x.mode + y.mode⟩ ys)
      (mem_support_repr_smul Φ hΦ hΦs hβ₂)
    let z : PBWMode Sl2ComplDeg := ⟨.fDeg, x.mode + y.mode⟩
    have hz_len : (z :: ys).length < n := by simp at hl_len; omega
    have hstep_z := ih (z :: ys).length hz_len (z :: ys) le_rfl β hβ₂'
    have hwfl_z : wordFLen (z :: ys) = wordFLen (x :: y :: ys) := by
      rw [wordFLen_cons, wordFLen_cons, wordFLen_cons, hxdeg, hydeg]; simp [z]
    have hwhl_z : wordHLen (z :: ys) + 1 = wordHLen (x :: y :: ys) := by
      rw [wordHLen_cons, wordHLen_cons, wordHLen_cons, hxdeg, hydeg]; simp [z]; omega
    refine ⟨hstep_z.1.trans hwfl_z, by omega, fun m hm ↦ ?_, fun heq ↦ by omega⟩
    rcases List.mem_cons.mp (hstep_z.2.2.1 m hm) with hmz | hmys
    · simp [z] at hmz
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmys)
  · exfalso; apply hxy; left; rw [hxdeg, hydeg]; exact fDeg_lt_hDeg
  · have hx_eq : x = ⟨.hDeg, x.mode⟩ := PBWMode.ext hxdeg rfl
    have hy_eq : y = ⟨.hDeg, y.mode⟩ := PBWMode.ext hydeg rfl
    have hbr :
        ⁅(affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs),
         (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ =
          (if x.mode + y.mode = 0 then (y.mode : ℂ) * Φ sl2H sl2H else 0) •
            kCenter Φ hΦ hΦs := by
      rw [hx_eq, hy_eq, coe_affineSl2ComplBasis_hDeg, coe_affineSl2ComplBasis_hDeg,
        lie_hLoop_hLoop]
    rw [hbr, iota_smul, uea_c_smul_smul, repr_smul_complex] at hβ₂
    have hβ₂' := mem_support_repr_congr Φ hΦ hΦs
      (iota_kCenter_smul_sl2Monomial Φ hΦ hΦs φ kDot ys) (mem_support_repr_smul Φ hΦ hΦs hβ₂)
    rw [repr_smul_complex] at hβ₂'
    have hβ₂'' := mem_support_repr_smul Φ hΦ hΦs hβ₂'
    have hys_len2 : ys.length < n := by simp at hl_len; omega
    have hstep_ys := ih ys.length hys_len2 ys le_rfl β hβ₂''
    have hwfl_ys : wordFLen ys = wordFLen (x :: y :: ys) := by
      rw [wordFLen_cons, wordFLen_cons, hxdeg, hydeg]; simp
    have hwhl_ys : wordHLen ys + 2 = wordHLen (x :: y :: ys) := by
      rw [wordHLen_cons, wordHLen_cons, hxdeg, hydeg]; simp; omega
    refine ⟨hstep_ys.1.trans hwfl_ys, by omega, fun m hm ↦ ?_, fun heq ↦ by omega⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hstep_ys.2.2.1 m hm))

private lemma word_sort_swap_step (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (n : ℕ)
    (ih : WordSortIH Φ hΦ hΦs φ kDot n)
    {x y : PBWMode Sl2ComplDeg} {ys : List (PBWMode Sl2ComplDeg)}
    (hl : (y :: ys).Pairwise (· ≤ ·)) (hl_len : (y :: ys).length < n) (hxy : ¬ x ≤ y)
    (ihl : ∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs (x :: ys) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support,
      WordInvProp (x :: ys) β)
    {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs (x :: y :: ys) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support) :
    WordInvProp (x :: y :: ys) β := by
  let v_ys := sl2Monomial Φ hΦ hΦs ys •
    whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
  let v_xys := sl2Monomial Φ hΦ hΦs (x :: ys) •
    whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
  have hcomm :
      sl2Monomial Φ hΦ hΦs (x :: y :: ys) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) =
        UniversalEnvelopingAlgebra.ι ℂ
            (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs) • v_xys +
          UniversalEnvelopingAlgebra.ι ℂ
            ⁅(affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs),
             (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ • v_ys := by
    have hlie :
        UniversalEnvelopingAlgebra.ι ℂ
            (affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs) *
          UniversalEnvelopingAlgebra.ι ℂ
            (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs) =
        UniversalEnvelopingAlgebra.ι ℂ
            (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs) *
          UniversalEnvelopingAlgebra.ι ℂ
            (affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs) +
        UniversalEnvelopingAlgebra.ι ℂ
          ⁅(affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs),
           (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ := by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]; abel
    rw [sl2Monomial_cons, sl2Monomial_cons, ← mul_assoc, hlie, add_mul, uea_add_smul]
    congr 1
    · rw [mul_assoc, uea_mul_smul, ← sl2Monomial_cons]
    · rw [uea_mul_smul]
  rw [hcomm, repr_add] at hβ
  rcases mem_support_repr_add Φ hΦ hΦs hβ with hβ₁ | hβ₂
  · rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v_xys, uea_finset_smul_sum, repr_sum] at hβ₁
    obtain ⟨μ, hμ, hβ_μ⟩ := mem_support_finset_sum hβ₁
    have hβ_μ' := mem_support_repr_uea_c_smul Φ hΦ hΦs _ hβ_μ
    have hμ_inv := ihl μ hμ
    have hβ_μ'' := mem_support_repr_congr Φ hΦ hΦs
      (iota_compl_smul_affineSl2PBWBasis Φ hΦ hΦs φ kDot y μ) hβ_μ'
    have hstep_y : WordInvProp (y :: μ.toMultiset.sort (· ≤ ·)) β := by
      by_cases hμ_h_eq : hLen μ = wordHLen (x :: ys)
      · have hμ_eq : μ = Multiset.toFinsupp ((x :: ys : List (PBWMode Sl2ComplDeg)) :
            Multiset (PBWMode Sl2ComplDeg)) := hμ_inv.2.2.2 hμ_h_eq
        have hpair_y : (y :: μ.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
          refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, Multiset.pairwise_sort _ _⟩
          rw [Multiset.mem_sort, Finsupp.mem_toMultiset, hμ_eq, Finsupp.mem_support_iff,
            Multiset.toFinsupp_apply] at hz
          rcases List.mem_cons.mp
              (Multiset.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hz))) with rfl | hzys
          · exact le_of_not_ge hxy
          · exact (List.pairwise_cons.mp hl).1 z hzys
        exact word_inv_of_pairwise Φ hΦ hΦs φ kDot hpair_y hβ_μ''
      · have hyl_len : (y :: μ.toMultiset.sort (· ≤ ·)).length < n := by
          simp only [List.length_cons, Multiset.length_sort,
            Finsupp.card_toMultiset_eq_degree, ← lth_def]
          have := lth_eq_fLen_add_hLen μ; have := wordFLen_add_wordHLen (x :: ys)
          have := hμ_inv.1; have := hμ_inv.2.1; simp only [List.length_cons] at *; omega
        exact ih (y :: μ.toMultiset.sort (· ≤ ·)).length hyl_len
          (y :: μ.toMultiset.sort (· ≤ ·)) le_rfl β hβ_μ''
    have hwfl_y : wordFLen (y :: μ.toMultiset.sort (· ≤ ·)) = wordFLen (x :: y :: ys) := by
      rw [wordFLen_cons, wordFLen_sort, hμ_inv.1, wordFLen_cons, wordFLen_cons,
        wordFLen_cons]; omega
    have hwhl_y : wordHLen (y :: μ.toMultiset.sort (· ≤ ·)) ≤ wordHLen (x :: y :: ys) := by
      have h2 := hμ_inv.2.1; rw [wordHLen_cons] at h2
      rw [wordHLen_cons, wordHLen_sort, wordHLen_cons, wordHLen_cons]; omega
    refine ⟨hstep_y.1.trans hwfl_y, le_trans hstep_y.2.1 hwhl_y, fun m hm ↦ ?_, fun heq ↦ ?_⟩
    · rcases List.mem_cons.mp (hstep_y.2.2.1 m hm) with hmy | hmsort
      · rw [hmy]; simp
      · rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hmsort
        rcases List.mem_cons.mp (hμ_inv.2.2.1 m hmsort) with hmx | hmys
        · rw [hmx]; simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmys)
    · have hμ_h : hLen μ = wordHLen (x :: ys) := by
        have h1 := hstep_y.2.1; have h2 := hμ_inv.2.1
        rw [wordHLen_cons, wordHLen_sort] at h1; rw [wordHLen_cons] at h2 ⊢
        rw [wordHLen_cons, wordHLen_cons] at heq; omega
      have hβ_eq := hstep_y.2.2.2 (by
        rw [wordHLen_cons, wordHLen_cons] at heq
        rw [wordHLen_cons, wordHLen_sort, hμ_h, wordHLen_cons]; omega)
      rw [hβ_eq, toFinsupp_cons, toFinsupp_sort, hμ_inv.2.2.2 hμ_h]
      ext p; simp [Finsupp.add_apply, Finsupp.single_apply, Multiset.toFinsupp_apply,
        List.count_cons]; omega
  · exact word_sort_swap_bracket_step Φ hΦ hΦs φ kDot n ih hl_len hxy hβ₂

private lemma word_sort_sl2_invariant (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    ∀ (n : ℕ) (w : List (PBWMode Sl2ComplDeg)), w.length ≤ n →
      ∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
        (sl2Monomial Φ hΦ hΦs w • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support, WordInvProp w β := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen; cases w with
    | nil => exact fun β hβ ↦ word_inv_of_pairwise Φ hΦ hΦs φ kDot List.Pairwise.nil hβ
    | cons x xs =>
      have hxs_len : xs.length < n := by simp at hlen; omega
      have hstep : ∀ (l : List (PBWMode Sl2ComplDeg)),
          l.Pairwise (· ≤ ·) → l.length < n →
          ∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
            (sl2Monomial Φ hΦ hΦs (x :: l) • whittakerGen (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))).support,
            WordInvProp (x :: l) β := by
        intro l hl hl_len; induction l with
        | nil =>
          exact fun β hβ ↦ word_inv_of_pairwise Φ hΦ hΦs φ kDot (List.pairwise_singleton _ x) hβ
        | cons y ys ihl =>
          by_cases hxy : x ≤ y
          · have hpair : (x :: y :: ys).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
              ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hxy)
                (fun h ↦ le_trans hxy ((List.pairwise_cons.mp hl).1 z h)), hl⟩
            exact fun β hβ ↦ word_inv_of_pairwise Φ hΦ hΦs φ kDot hpair hβ
          · exact fun β hβ ↦ word_sort_swap_step Φ hΦ hΦs φ kDot n ih hl hl_len hxy
              (ihl (List.pairwise_cons.mp hl).2 (by simp at hl_len; omega)) hβ
      intro β hβ
      let v_xs := sl2Monomial Φ hΦ hΦs xs •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
      rw [sl2Monomial_cons, uea_mul_smul] at hβ
      change β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (UniversalEnvelopingAlgebra.ι ℂ
        (affineSl2ComplBasis Φ hΦ hΦs x : AffineSl2 Φ hΦ hΦs) • v_xs)).support at hβ
      rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v_xs, uea_finset_smul_sum, repr_sum] at hβ
      obtain ⟨μ, hμ, hβ_μ⟩ := mem_support_finset_sum hβ
      have hβ_μ' := mem_support_repr_uea_c_smul Φ hΦ hΦs _ hβ_μ
      have hμ_inv := ih xs.length hxs_len xs le_rfl μ hμ
      have hβ_μ'' := mem_support_repr_congr Φ hΦ hΦs
        (iota_compl_smul_affineSl2PBWBasis Φ hΦ hΦs φ kDot x μ) hβ_μ'
      have hsort_len : (μ.toMultiset.sort (· ≤ ·)).length < n := by
        rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, ← lth_def]
        have := lth_eq_fLen_add_hLen μ; have := wordFLen_add_wordHLen xs; omega
      have hres := hstep (μ.toMultiset.sort (· ≤ ·))
        (Multiset.pairwise_sort μ.toMultiset (· ≤ ·)) hsort_len β hβ_μ''
      have hwfl_x : wordFLen (x :: μ.toMultiset.sort (· ≤ ·)) = wordFLen (x :: xs) := by
        rw [wordFLen_cons, wordFLen_sort, hμ_inv.1, wordFLen_cons]
      have hwhl_x : wordHLen (x :: μ.toMultiset.sort (· ≤ ·)) ≤ wordHLen (x :: xs) := by
        rw [wordHLen_cons, wordHLen_sort, wordHLen_cons]; have := hμ_inv.2.1; omega
      refine ⟨hres.1.trans hwfl_x, le_trans hres.2.1 hwhl_x, fun m hm ↦ ?_, fun heq ↦ ?_⟩
      · rcases List.mem_cons.mp (hres.2.2.1 m hm) with hmx | hmsort
        · rw [hmx]; exact List.mem_cons_self
        · rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hmsort
          exact List.mem_cons_of_mem _ (hμ_inv.2.2.1 m hmsort)
      · have hμ_h : hLen μ = wordHLen xs := by
          have h1 := hres.2.1; have h2 := hμ_inv.2.1
          rw [wordHLen_cons, wordHLen_sort] at h1; rw [wordHLen_cons] at heq; omega
        have hμ_eq := hμ_inv.2.2.2 hμ_h
        have hβ_eq := hres.2.2.2 (by
          rw [wordHLen_cons] at heq; rw [wordHLen_cons, wordHLen_sort, hμ_h]; omega)
        rw [hβ_eq, toFinsupp_cons, toFinsupp_sort, hμ_eq, toFinsupp_cons]

private abbrev ShiftedSpecProp (k : ℤ) (u : List (PBWMode Sl2ComplDeg))
    (β : PBWMode Sl2ComplDeg →₀ ℕ) : Prop :=
  (fLen β ≤ wordFLen u ∧ wordFLen u ≤ fLen β + 1) ∧
    (fLen β = wordFLen u → hLen β + 1 ≤ wordHLen u ∧
      ∀ m : ℤ, ⟨.hDeg, m⟩ ∈ β.support → ⟨.hDeg, m⟩ ∈ u) ∧
    (fLen β + 1 = wordFLen u → hLen β ≤ wordHLen u + 1 ∧
      (hLen β = wordHLen u + 1 → ∃ n : ℤ, ⟨.fDeg, n⟩ ∈ u ∧
        β = Multiset.toFinsupp (u : Multiset (PBWMode Sl2ComplDeg)) -
          Finsupp.single ⟨.fDeg, n⟩ 1 + Finsupp.single ⟨.hDeg, k + n⟩ 1))

private abbrev ShiftedWordIH (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (ys : List (PBWMode Sl2ComplDeg)) : Prop :=
  ∀ (k' : ℤ), ∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
    ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k') -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T k'))) •
      (sl2Monomial Φ hΦ hΦs ys •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))).support,
    ShiftedSpecProp k' ys β

private lemma shifted_eLoop_smul_cons_left (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (y : PBWMode Sl2ComplDeg) (ys : List (PBWMode Sl2ComplDeg)) (k : ℤ)
    (ih : ShiftedWordIH Φ hΦ hΦs φ kDot ys) {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ₁ : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (UniversalEnvelopingAlgebra.ι ℂ (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs) •
        ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
              (φ (LaurentPolynomial.T k))) •
          (sl2Monomial Φ hΦ hΦs ys •
            whittakerGen (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))))).support) :
    ShiftedSpecProp k (y :: ys) β := by
  let v_ys := (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
        (φ (LaurentPolynomial.T k))) •
    (sl2Monomial Φ hΦ hΦs ys •
      whittakerGen (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))
  change β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
    (UniversalEnvelopingAlgebra.ι ℂ
      (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs) • v_ys)).support at hβ₁
  rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot v_ys, uea_finset_smul_sum, repr_sum] at hβ₁
  obtain ⟨μ, hμ, hβ_μ⟩ := mem_support_finset_sum hβ₁
  have hβ_μ' := mem_support_repr_uea_c_smul Φ hΦ hΦs _ hβ_μ
  have hμ_inv := ih k μ hμ
  have hβ_μ'' := mem_support_repr_congr Φ hΦ hΦs
    (iota_compl_smul_affineSl2PBWBasis Φ hΦ hΦs φ kDot y μ) hβ_μ'
  have hsort_inv := word_sort_sl2_invariant Φ hΦ hΦs φ kDot
    (y :: μ.toMultiset.sort (· ≤ ·)).length (y :: μ.toMultiset.sort (· ≤ ·)) le_rfl β hβ_μ''
  have hwfl_y : wordFLen (y :: μ.toMultiset.sort (· ≤ ·)) =
      (if y.deg = .fDeg then 1 else 0) + fLen μ := by rw [wordFLen_cons, wordFLen_sort]
  have hwhl_y : wordHLen (y :: μ.toMultiset.sort (· ≤ ·)) =
      (if y.deg = .hDeg then 1 else 0) + hLen μ := by rw [wordHLen_cons, wordHLen_sort]
  have hwfl_u : wordFLen (y :: ys) = (if y.deg = .fDeg then 1 else 0) + wordFLen ys :=
    wordFLen_cons y ys
  have hwhl_u : wordHLen (y :: ys) = (if y.deg = .hDeg then 1 else 0) + wordHLen ys :=
    wordHLen_cons y ys
  refine ⟨⟨by have := hsort_inv.1; have := hμ_inv.1.1; omega,
      by have := hsort_inv.1; have := hμ_inv.1.2; omega⟩, fun hfeq ↦ ?_, fun hf1 ↦ ?_⟩
  · have hfμ : fLen μ = wordFLen ys := by have := hsort_inv.1; have := hμ_inv.1.1; omega
    obtain ⟨hhμ, hmemμ⟩ := hμ_inv.2.1 hfμ
    refine ⟨by have := hsort_inv.2.1; omega, fun m hm ↦ ?_⟩
    rcases List.mem_cons.mp (hsort_inv.2.2.1 m hm) with hmy | hmsort
    · rw [hmy]; exact List.mem_cons_self
    · rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hmsort
      exact List.mem_cons_of_mem _ (hmemμ m hmsort)
  · have hfμ1 : fLen μ + 1 = wordFLen ys := by have := hsort_inv.1; have := hμ_inv.1.1; omega
    obtain ⟨hhμ1, hexμ⟩ := hμ_inv.2.2 hfμ1
    refine ⟨by have := hsort_inv.2.1; omega, fun hheq ↦ ?_⟩
    have hhμ_eq : hLen μ = wordHLen ys + 1 := by have := hsort_inv.2.1; omega
    obtain ⟨n, hn_mem, hμ_eq⟩ := hexμ hhμ_eq
    refine ⟨n, List.mem_cons_of_mem _ hn_mem, ?_⟩
    rw [hsort_inv.2.2.2 (by omega), toFinsupp_cons, toFinsupp_sort, hμ_eq, toFinsupp_cons]; ext p
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases hpy : y = p
    · subst hpy
      have hcnt_pos : (⟨.fDeg, n⟩ : PBWMode Sl2ComplDeg) = y → 1 ≤ ys.count y := fun h ↦
        List.count_pos_iff.mpr (h ▸ hn_mem)
      simp; by_cases h1 : (⟨.fDeg, n⟩ : PBWMode Sl2ComplDeg) = y
      · have := hcnt_pos h1; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte]; omega
    · simp [hpy]

private lemma lie_eLoop_complBasis_fDeg (y : PBWMode Sl2ComplDeg) (k : ℤ) (hydeg : y.deg = .fDeg) :
    ⁅eLoop Φ hΦ hΦs k, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ =
      hLoop Φ hΦ hΦs (k + y.mode) +
        (if k + y.mode = 0 then (y.mode : ℂ) * Φ sl2E sl2F else 0) • kCenter Φ hΦ hΦs := by
  have hy_eq : y = ⟨.fDeg, y.mode⟩ := PBWMode.ext hydeg rfl
  rw [hy_eq, coe_affineSl2ComplBasis_fDeg, lie_eLoop_fLoop]

private lemma exists_c_cent_lie_eLoop_fDeg (y : PBWMode Sl2ComplDeg) (k : ℤ)
    (hydeg : y.deg = .fDeg) :
    ∃ c : ℂ, ⁅eLoop Φ hΦ hΦs k, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ =
      hLoop Φ hΦ hΦs (k + y.mode) + c • kCenter Φ hΦ hΦs :=
  ⟨_, lie_eLoop_complBasis_fDeg Φ hΦ hΦs y k hydeg⟩

private lemma iota_bracket_fDeg_smul_v (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (y : PBWMode Sl2ComplDeg) (k : ℤ) (hydeg : y.deg = .fDeg)
    (v : Sl2WMod Φ hΦ hΦs φ kDot) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.ι ℂ
        ⁅eLoop Φ hΦ hΦs k, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ • v =
      UniversalEnvelopingAlgebra.ι ℂ (hLoop Φ hΦ hΦs (k + y.mode)) • v +
        c • (UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) • v) := by
  obtain ⟨c, hbr⟩ := exists_c_cent_lie_eLoop_fDeg Φ hΦ hΦs y k hydeg
  exact ⟨c, by rw [hbr, iota_add, iota_smul, uea_add_smul, uea_c_smul_smul]⟩

private lemma support_linearMap_iota_bracket_fDeg_smul (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (f : Sl2WMod Φ hΦ hΦs φ kDot →ₗ[ℂ] ((PBWMode Sl2ComplDeg →₀ ℕ) →₀ ℂ))
    (y : PBWMode Sl2ComplDeg) (k : ℤ) (hydeg : y.deg = .fDeg)
    (v : Sl2WMod Φ hΦ hΦs φ kDot) {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ₂ : β ∈ (f (UniversalEnvelopingAlgebra.ι ℂ
      ⁅eLoop Φ hΦ hΦs k,
        (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ • v)).support) :
    β ∈ (f (UniversalEnvelopingAlgebra.ι ℂ (hLoop Φ hΦ hΦs (k + y.mode)) • v)).support ∨
    β ∈ (f (UniversalEnvelopingAlgebra.ι ℂ (kCenter Φ hΦ hΦs) • v)).support := by
  obtain ⟨c_cent, hv⟩ := iota_bracket_fDeg_smul_v Φ hΦ hΦs φ kDot y k hydeg v
  rw [hv, f.map_add, f.map_smul] at hβ₂
  rcases Finset.mem_union.mp (Finsupp.support_add hβ₂) with hβ₂a | hβ₂b
  · exact Or.inl hβ₂a
  · exact Or.inr (Finsupp.support_smul hβ₂b)

private lemma shifted_eLoop_smul_cons_right_fDeg (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (y : PBWMode Sl2ComplDeg) (ys : List (PBWMode Sl2ComplDeg)) (k : ℤ)
    (hydeg : y.deg = .fDeg) {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ₂ : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (UniversalEnvelopingAlgebra.ι ℂ
          ⁅eLoop Φ hΦ hΦs k,
            (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ •
        (sl2Monomial Φ hΦ hΦs ys •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))).support) :
    ShiftedSpecProp k (y :: ys) β := by
  rcases support_linearMap_iota_bracket_fDeg_smul Φ hΦ hΦs φ kDot
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr.toLinearMap y k hydeg _ hβ₂ with
    hβ₂a | hβ₂b
  · have hy_eq : y = ⟨.fDeg, y.mode⟩ := PBWMode.ext hydeg rfl
    have hβ₂a' := mem_support_repr_congr Φ hΦ hΦs
      (iota_hLoop_smul_sl2Monomial Φ hΦ hΦs φ kDot (k + y.mode) ys) hβ₂a
    let z : PBWMode Sl2ComplDeg := ⟨.hDeg, k + y.mode⟩
    have hsort_z := word_sort_sl2_invariant Φ hΦ hΦs φ kDot (z :: ys).length (z :: ys)
      le_rfl β hβ₂a'
    have hwfl_z : wordFLen (z :: ys) + 1 = wordFLen (y :: ys) := by
      rw [wordFLen_cons, wordFLen_cons, hydeg]; simp [z]; omega
    have hwhl_z : wordHLen (z :: ys) = wordHLen (y :: ys) + 1 := by
      rw [wordHLen_cons, wordHLen_cons, hydeg]; simp [z]; omega
    refine ⟨⟨by have := hsort_z.1; omega, by have := hsort_z.1; omega⟩,
      fun hfeq ↦ by have := hsort_z.1; omega, fun _ ↦ ?_⟩
    refine ⟨by have := hsort_z.2.1; omega, fun hheq ↦ ?_⟩
    refine ⟨y.mode, by rw [← hy_eq]; exact List.mem_cons_self, ?_⟩
    rw [hsort_z.2.2.2 (by omega), hy_eq, toFinsupp_cons, toFinsupp_cons]
    ext p
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    generalize (Multiset.toFinsupp (ys : Multiset (PBWMode Sl2ComplDeg))) p = c
    by_cases hpf : (⟨.fDeg, y.mode⟩ : PBWMode Sl2ComplDeg) = p
    · subst hpf
      have hne : (⟨.hDeg, k + y.mode⟩ : PBWMode Sl2ComplDeg) ≠ ⟨.fDeg, y.mode⟩ := by
        intro h; cases h
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpf]
      by_cases hph : (⟨.hDeg, k + y.mode⟩ : PBWMode Sl2ComplDeg) = p
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hph h]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hph]; omega
  · have hβ₂b' := mem_support_repr_congr Φ hΦ hΦs
      (iota_kCenter_smul_sl2Monomial Φ hΦ hΦs φ kDot ys) hβ₂b
    rw [repr_smul_complex] at hβ₂b'
    have hsort_ys := word_sort_sl2_invariant Φ hΦ hΦs φ kDot ys.length ys le_rfl β
      (mem_support_repr_smul Φ hΦ hΦs hβ₂b')
    have hwfl_ys : wordFLen ys + 1 = wordFLen (y :: ys) := by
      rw [wordFLen_cons, hydeg]; simp only [↓reduceIte]; omega
    have hwhl_ys : wordHLen ys = wordHLen (y :: ys) := by
      rw [wordHLen_cons, hydeg]; simp only [reduceCtorEq, ↓reduceIte, zero_add]
    refine ⟨⟨by have := hsort_ys.1; omega, by have := hsort_ys.1; omega⟩,
      fun hfeq ↦ by have := hsort_ys.1; omega, fun _ ↦ ?_⟩
    refine ⟨by have := hsort_ys.2.1; omega, fun hheq ↦ by have := hsort_ys.2.1; omega⟩

private lemma shifted_eLoop_smul_cons_right_hDeg (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (y : PBWMode Sl2ComplDeg) (ys : List (PBWMode Sl2ComplDeg)) (k : ℤ)
    (ih : ShiftedWordIH Φ hΦ hΦs φ kDot ys) (hydeg : y.deg = .hDeg)
    {β : PBWMode Sl2ComplDeg →₀ ℕ}
    (hβ₂ : β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (UniversalEnvelopingAlgebra.ι ℂ
          ⁅eLoop Φ hΦ hΦs k,
            (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ •
        (sl2Monomial Φ hΦ hΦs ys •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))).support) :
    ShiftedSpecProp k (y :: ys) β := by
  have hy_eq : y = ⟨.hDeg, y.mode⟩ := PBWMode.ext hydeg rfl
  have hbr : ⁅eLoop Φ hΦ hΦs k, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆ =
      (-2 : ℂ) • eLoop Φ hΦ hΦs (k + y.mode) := by
    rw [hy_eq, coe_affineSl2ComplBasis_hDeg, lie_eLoop_hLoop]
  have hsplit : UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs (k + y.mode)) =
      (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs (k + y.mode)) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T (k + y.mode)))) +
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
        (φ (LaurentPolynomial.T (k + y.mode))) := (sub_add_cancel _ _).symm
  rw [hbr, iota_smul, uea_c_smul_smul, repr_smul_complex] at hβ₂
  have hβ₂' := mem_support_repr_smul Φ hΦ hΦs hβ₂
  rw [hsplit, uea_add_smul, algebraMap_smul, repr_add] at hβ₂'
  have hwfl_ys : wordFLen ys = wordFLen (y :: ys) := by simp [wordFLen, hydeg]
  have hwhl_ys : wordHLen ys + 1 = wordHLen (y :: ys) := by simp [wordHLen, hydeg]
  rcases mem_support_repr_add Φ hΦ hΦs hβ₂' with hβ₂a | hβ₂b
  · have hrec_ys := ih (k + y.mode) β hβ₂a
    refine ⟨⟨by have := hrec_ys.1.1; omega, by have := hrec_ys.1.2; omega⟩,
      fun hfeq ↦ ?_, fun hf1 ↦ ?_⟩
    · obtain ⟨hhys, hmemys⟩ := hrec_ys.2.1 (by omega)
      exact ⟨by omega, fun m hm ↦ List.mem_cons_of_mem _ (hmemys m hm)⟩
    · obtain ⟨hhys1, _⟩ := hrec_ys.2.2 (by omega); exact ⟨by omega, fun hheq ↦ by omega⟩
  · rw [repr_smul_complex] at hβ₂b
    have hsort_ys := word_sort_sl2_invariant Φ hΦ hΦs φ kDot ys.length ys le_rfl β
      (mem_support_repr_smul Φ hΦ hΦs hβ₂b)
    refine ⟨⟨by have := hsort_ys.1; omega, by have := hsort_ys.1; omega⟩,
      fun _ ↦ ?_, fun hf1 ↦ ?_⟩
    · exact ⟨by have := hsort_ys.2.1; omega,
        fun m hm ↦ List.mem_cons_of_mem _ (hsort_ys.2.2.1 m hm)⟩
    · have := hsort_ys.1; omega

private lemma shifted_eLoop_smul_word_spec (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) :
    ∀ (u : List (PBWMode Sl2ComplDeg)), ShiftedWordIH Φ hΦ hΦs φ kDot u
  | [] => fun k β hβ ↦ by
    rw [sl2Monomial_nil, one_smul, shifted_eLoop_smul_whittakerGen, map_zero,
      Finsupp.support_zero] at hβ; simp at hβ
  | y :: ys => by
    intro k β hβ; have ih := shifted_eLoop_smul_word_spec φ kDot ys
    rw [sl2Monomial_cons, ← mul_smul, ← mul_assoc, sub_algebraMap_mul_ι, add_mul,
      add_smul, mul_smul, mul_smul, mul_smul, repr_add] at hβ
    rcases mem_support_repr_add Φ hΦ hΦs hβ with hβ₁ | hβ₂
    · exact shifted_eLoop_smul_cons_left Φ hΦ hΦs φ kDot y ys k ih hβ₁
    · cases hydeg : y.deg
      · exact shifted_eLoop_smul_cons_right_fDeg Φ hΦ hΦs φ kDot y ys k hydeg hβ₂
      · exact shifted_eLoop_smul_cons_right_hDeg Φ hΦ hΦs φ kDot y ys k ih hydeg hβ₂

/-- Bi-degree support invariant for `(e ⊗ t^k - φ(t^k))` acting on a PBW basis vector
`affineSl2PBWBasis Φ hΦ hΦs φ kDot α`. -/
abbrev ShiftedPBWSpecProp (k : ℤ) (α β : PBWMode Sl2ComplDeg →₀ ℕ) : Prop :=
  (fLen β ≤ fLen α ∧ fLen α ≤ fLen β + 1) ∧
    (fLen β = fLen α → hLen β + 1 ≤ hLen α ∧
      ∀ m : ℤ, ⟨.hDeg, m⟩ ∈ β.support → ⟨.hDeg, m⟩ ∈ α.support) ∧
    (fLen β + 1 = fLen α → hLen β ≤ hLen α + 1 ∧
      (hLen β = hLen α + 1 → ∃ n : ℤ, ⟨.fDeg, n⟩ ∈ α.support ∧
        β = α - Finsupp.single ⟨.fDeg, n⟩ 1 + Finsupp.single ⟨.hDeg, k + n⟩ 1))

/-- Support invariant for `(e ⊗ t^k - φ(t^k))` acting on any PBW basis vector
`affineSl2PBWBasis Φ hΦ hΦs φ kDot α`. -/
theorem shifted_eLoop_smul_pbwBasis_spec (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (α : PBWMode Sl2ComplDeg →₀ ℕ) (k : ℤ) :
    ∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
            (φ (LaurentPolynomial.T k))) •
        affineSl2PBWBasis Φ hΦ hΦs φ kDot α)).support,
      ShiftedPBWSpecProp k α β := by
  intro β hβ; rw [affineSl2PBWBasis_apply, ← sl2Monomial_eq_pbwMonomial] at hβ
  have hspec := shifted_eLoop_smul_word_spec Φ hΦ hΦs φ kDot (α.toMultiset.sort (· ≤ ·)) k β hβ
  dsimp only [ShiftedSpecProp] at hspec; rw [wordFLen_sort, wordHLen_sort] at hspec
  refine ⟨⟨hspec.1.1, hspec.1.2⟩, fun hfeq ↦ ?_, fun hf1 ↦ ?_⟩
  · obtain ⟨hh, hmem⟩ := hspec.2.1 hfeq
    exact ⟨hh, fun m hm ↦ by simpa [Multiset.mem_sort, Finsupp.mem_toMultiset] using hmem m hm⟩
  · obtain ⟨hh, hex⟩ := hspec.2.2 hf1; refine ⟨hh, fun hheq ↦ ?_⟩
    obtain ⟨n, hn_sort, hβ_eq⟩ := hex hheq
    rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hn_sort
    rw [toFinsupp_sort] at hβ_eq; exact ⟨n, hn_sort, hβ_eq⟩

private lemma hLen_promote_fMode (α : PBWMode Sl2ComplDeg →₀ ℕ) (k n₀ : ℤ) :
    hLen (α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1) = hLen α + 1 := by
  rw [hLen_add, hLen_single]; simp only [↓reduceIte]; congr 1
  simp only [hLen, lthAt_def]
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_tsub _ (by intro p _; simp)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.deg = .hDeg
  · have hne : (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) ≠ p := fun h ↦ by cases h; simp at hp
    simp [hp, Finsupp.tsub_apply, hne]
  · simp [hp]

private lemma fLen_promote_fMode_bounds (α : PBWMode Sl2ComplDeg →₀ ℕ) (k n₀ : ℤ) :
    let γ := α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1
    fLen γ ≤ fLen α ∧ fLen α ≤ fLen γ + 1 := by
  intro γ; have hγf : fLen γ = fLen (α - Finsupp.single ⟨.fDeg, n₀⟩ 1) := by
    simp only [γ, fLen_add, fLen_single, reduceCtorEq, ↓reduceIte, add_zero]
  rw [hγf]; refine ⟨?_, ?_⟩
  · simp only [fLen, lthAt_def]
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_tsub _ (by intro p _; simp)]
    exact Finset.sum_le_sum fun p _ ↦ by by_cases hp : p.deg = .fDeg <;> simp [hp]
  · let s₀ := Finsupp.single (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) 1
    have hsupp : α.support ⊆ ((α - s₀) + s₀).support := fun p hp ↦ by
      rw [Finsupp.mem_support_iff] at hp ⊢
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]; omega
    have hsum_le : fLen α ≤ fLen ((α - s₀) + s₀) := by
      simp only [fLen, lthAt_def]
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro p _; simp)]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp : p.deg = .fDeg
      · simp only [hp, ↓reduceIte, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        omega
      · simp [hp]
    rw [fLen_add, fLen_single] at hsum_le; simp only [↓reduceIte] at hsum_le; exact hsum_le

private lemma repr_sl2Monomial_eq_one_of_toFinsupp_eq (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (w' : List (PBWMode Sl2ComplDeg)) (γ₀ : PBWMode Sl2ComplDeg →₀ ℕ)
    (hw'_is : Multiset.toFinsupp (w' : Multiset (PBWMode Sl2ComplDeg)) = γ₀)
    (hw'_len : w'.length = lth γ₀) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs w' •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) γ₀ = 1 := by
  obtain ⟨err, herr_mem, hw'_decomp⟩ :=
    pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
      (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs) w'
  have hdec : (@instDecidableEqPBWMode Sl2ComplDeg instDecidableEqSl2ComplDeg) =
      (@instDecidableEqPBWMode Sl2ComplDeg (fun a b ↦ LinearOrder.toDecidableEq a b)) :=
    Subsingleton.elim _ _
  rw [← sl2Monomial_eq_pbwMonomial, ← hdec] at hw'_decomp
  rw [repr_apply_congr Φ hΦ hΦs hw'_decomp γ₀, hw'_is]
  change ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
    (affineSl2PBWBasis Φ hΦ hΦs φ kDot γ₀ + err)) γ₀ = 1
  rw [repr_add, Finsupp.add_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have herr_0 : ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr err) γ₀ = 0 := by
    refine pbwSpanLt_induction (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
      (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs)
      (p := fun v ↦ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v) γ₀ = 0) ?_ (by simp)
      (fun v₁ v₂ h1 h2 ↦ by rw [repr_add, Finsupp.add_apply, h1, h2, add_zero])
      (fun c v h1 ↦ by rw [repr_smul_complex, Finsupp.smul_apply, h1, smul_zero]) herr_mem
    intro β hβ_lt
    change ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (affineSl2PBWBasis Φ hΦ hΦs φ kDot β)) γ₀ = 0
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    simp [show β ≠ γ₀ by intro h; subst h; omega]
  rw [herr_0, add_zero]

private lemma repr_c_smul_apply (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ) (c : ℂ)
    (v : Sl2WMod Φ hΦ hΦs φ kDot) (γ : PBWMode Sl2ComplDeg →₀ ℕ) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr (c • v)) γ =
      c * ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v) γ := by
  rw [repr_smul_complex, Finsupp.smul_apply, smul_eq_mul]

private lemma coeff_promoted_term_fDeg (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (α : PBWMode Sl2ComplDeg →₀ ℕ) (k n₀ : ℤ)
    (huniq : ∀ n : ℤ, ⟨.fDeg, n⟩ ∈ α.support → k + n = k + n₀ → n = n₀)
    (j : Fin (α.toMultiset.sort (· ≤ ·)).length)
    (hjdeg : ((α.toMultiset.sort (· ≤ ·)).get j).deg = .fDeg) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs ((α.toMultiset.sort (· ≤ ·)).take j) •
        (UniversalEnvelopingAlgebra.ι ℂ
            ⁅eLoop Φ hΦ hΦs k,
              (affineSl2ComplBasis Φ hΦ hΦs ((α.toMultiset.sort (· ≤ ·)).get j) :
                AffineSl2 Φ hΦ hΦs)⁆ •
          (sl2Monomial Φ hΦ hΦs ((α.toMultiset.sort (· ≤ ·)).drop (j + 1)) •
            whittakerGen (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))))
      (α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1) =
      if (α.toMultiset.sort (· ≤ ·)).get j = ⟨.fDeg, n₀⟩ then 1 else 0 := by
  let w := α.toMultiset.sort (· ≤ ·)
  let γ₀ : PBWMode Sl2ComplDeg →₀ ℕ :=
    α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1
  have hγ₀_hLen : hLen γ₀ = hLen α + 1 := hLen_promote_fMode α k n₀
  have hw_split : w = w.take j ++ w.get j :: w.drop (j + 1) := by simp
  have hcount_h : hLen α =
      wordHLen (w.take j) + (if (w.get j).deg = .hDeg then 1 else 0) +
        wordHLen (w.drop (j + 1)) := by
    rw [← wordHLen_sort α]; change wordHLen w = _; conv_lhs => rw [hw_split]
    simp only [wordHLen, List.countP_append, List.countP_cons, decide_eq_true_eq]; omega
  have hj_eq : w.get j = ⟨.fDeg, (w.get j).mode⟩ := PBWMode.ext hjdeg rfl
  let z : PBWMode Sl2ComplDeg := ⟨.hDeg, k + (w.get j).mode⟩
  let w' : List (PBWMode Sl2ComplDeg) := w.take j ++ z :: w.drop (j + 1)
  change ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
    (sl2Monomial Φ hΦ hΦs (w.take j) •
      (UniversalEnvelopingAlgebra.ι ℂ
          ⁅eLoop Φ hΦ hΦs k,
            (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆ •
        (sl2Monomial Φ hΦ hΦs (w.drop (j + 1)) •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))))) γ₀ = _
  obtain ⟨c_cent, hbr⟩ := exists_c_cent_lie_eLoop_fDeg Φ hΦ hΦs (w.get j) k hjdeg
  rw [hbr, iota_add, iota_smul, uea_add_smul, uea_c_smul_smul, uea_smul_add,
    sl2Monomial_hLoop_sl2Monomial, uea_smul_c_smul, iota_kCenter_smul_sl2Monomial,
    uea_smul_c_smul, sl2Monomial_append_smul, repr_add, Finsupp.add_apply,
    repr_c_smul_apply, repr_c_smul_apply]
  have hcent_zero : ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs (w.take j ++ w.drop (j + 1)) •
        whittakerGen (affineSl2Subalg Φ hΦ hΦs)
          (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))) γ₀ = 0 := by
    by_contra hne0
    have hinv := word_sort_sl2_invariant Φ hΦ hΦs φ kDot
      (w.take j ++ w.drop (j + 1)).length (w.take j ++ w.drop (j + 1)) le_rfl γ₀
      (Finsupp.mem_support_iff.mpr hne0)
    have hinv_h : hLen γ₀ ≤ wordHLen (w.take j ++ w.drop (j + 1)) := hinv.2.1
    simp only [wordHLen, List.countP_append] at hcount_h hinv_h ⊢
    have hjdeg' : (w.get j).deg = .fDeg := hjdeg
    simp only [hjdeg', reduceCtorEq, ↓reduceIte, add_zero] at hcount_h; omega
  simp only [hcent_zero, mul_zero, add_zero]
  have hwh_w' : wordHLen w' = hLen α + 1 := by
    simp only [w', z, wordHLen_append, wordHLen_cons, ↓reduceIte]
    have hjdeg' : (w.get j).deg = .fDeg := hjdeg
    simp only [hjdeg', reduceCtorEq, ↓reduceIte, add_zero] at hcount_h; omega
  have hw'_multi : Multiset.toFinsupp (w' : Multiset (PBWMode Sl2ComplDeg)) =
      α - Finsupp.single (w.get j) 1 + Finsupp.single z 1 := by
    have hα_w : Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg)) = α := toFinsupp_sort α
    apply Finsupp.ext; intro p; have hp := DFunLike.congr_fun hα_w p
    rw [hw_split] at hp; dsimp only [w'] at *
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Multiset.toFinsupp_apply, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.count_add,
      Multiset.count_cons, Finsupp.single_apply] at hp ⊢
    generalize Multiset.count p (w.take j : Multiset (PBWMode Sl2ComplDeg)) = c₁ at hp ⊢
    generalize Multiset.count p (w.drop (j + 1) : Multiset (PBWMode Sl2ComplDeg)) = c₂ at hp ⊢
    simp only [eq_comm (a := w.get j), eq_comm (a := z)] at hp ⊢
    split_ifs at hp ⊢ with h1 h2 <;> omega
  by_cases hmode_eq : (w.get j).mode = n₀
  · have hj_is : w.get j = ⟨.fDeg, n₀⟩ := PBWMode.ext hjdeg hmode_eq
    have hrhs1 : (if (α.toMultiset.sort (· ≤ ·)).get j = ⟨.fDeg, n₀⟩ then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun hne ↦ absurd hj_is hne
    refine Eq.trans ?_ hrhs1.symm
    have hw'_is : Multiset.toFinsupp (w' : Multiset (PBWMode Sl2ComplDeg)) = γ₀ := by
      rw [hw'_multi, hj_is]; dsimp only [z, γ₀]; rw [hmode_eq]
    have hw'_len : w'.length = lth γ₀ := by
      have hw_len : w.length = lth α := by
        rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]; rfl
      have hα_pos : 1 ≤ α ⟨.fDeg, n₀⟩ := by
        rw [← hj_is, ← Finsupp.count_toMultiset]
        exact Multiset.count_pos.mpr ((Multiset.mem_sort (· ≤ ·)).mp (List.get_mem w j))
      have hγ₀_f : fLen γ₀ + 1 = fLen α := by
        have hsub_add : (α - Finsupp.single (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) 1) +
            Finsupp.single (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) 1 = α := by
          ext q; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]; split_ifs with hq <;> [subst hq; skip] <;> omega
        have h1 := congrArg fLen hsub_add; rw [fLen_add, fLen_single] at h1
        simp only [↓reduceIte] at h1
        have h2 : fLen γ₀ = fLen (α - Finsupp.single (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) 1) := by
          simp only [γ₀, fLen_add, fLen_single, reduceCtorEq, ↓reduceIte, add_zero]
        omega
      have hlth_γ₀ : lth γ₀ = lth α := by rw [lth_eq_fLen_add_hLen, lth_eq_fLen_add_hLen]; omega
      have hj_lt : (j : ℕ) < w.length := j.2
      have htake : (w.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
      have hdrop : (w.drop (j + 1)).length = w.length - (j + 1) := List.length_drop
      have hw'_l : w'.length = (w.take j).length + ((w.drop (j + 1)).length + 1) := by
        simp only [w', List.length_append, List.length_cons]
      omega
    exact repr_sl2Monomial_eq_one_of_toFinsupp_eq Φ hΦ hΦs φ kDot w' γ₀ hw'_is hw'_len
  · have hj_ne : w.get j ≠ ⟨.fDeg, n₀⟩ := fun h ↦ hmode_eq (congrArg PBWMode.mode h)
    have hrhs0 : (if (α.toMultiset.sort (· ≤ ·)).get j = ⟨.fDeg, n₀⟩ then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne
    refine Eq.trans ?_ hrhs0.symm
    by_contra hne0
    have hinv := word_sort_sl2_invariant Φ hΦ hΦs φ kDot w'.length w' le_rfl γ₀
      (Finsupp.mem_support_iff.mpr hne0)
    have hw'_eq_γ₀ := hinv.2.2.2 (by omega)
    have hγ₀_z : γ₀ z = w'.count z := by
      rw [hw'_eq_γ₀, Multiset.toFinsupp_apply, ← Multiset.coe_count]
    rw [hw'_multi] at hw'_eq_γ₀
    have hz_ne_h0 : z ≠ ⟨.hDeg, k + n₀⟩ := by
      intro h
      have hj_mem_α : ⟨.fDeg, (w.get j).mode⟩ ∈ α.support := by
        rw [← hj_eq, Finsupp.mem_support_iff, ← Finsupp.count_toMultiset]
        exact Nat.ne_of_gt (Multiset.count_pos.mpr
          ((Multiset.mem_sort (· ≤ ·)).mp (List.get_mem w j)))
      exact hmode_eq (huniq _ hj_mem_α (congrArg PBWMode.mode h))
    have hz_ne_f0 : (⟨.fDeg, n₀⟩ : PBWMode Sl2ComplDeg) ≠ z := fun h ↦ by
      have := congrArg PBWMode.deg h; simp [z] at this
    have hγ₀_z' : γ₀ z = α z := by
      simp only [γ₀, Finsupp.add_apply, Finsupp.tsub_apply]
      rw [Finsupp.single_eq_of_ne (Ne.symm hz_ne_f0), Finsupp.single_eq_of_ne hz_ne_h0,
        Nat.sub_zero, add_zero]
    have hz_in_γ₀ : 1 ≤ γ₀ z := by
      have hz_mem_w' : z ∈ w' := List.mem_append.mpr (Or.inr List.mem_cons_self)
      have hz_pos : 0 < w'.count z := List.count_pos_iff.mpr hz_mem_w'
      omega
    have hz_ne_wj : z ≠ w.get j := fun h ↦ by
      have := congrArg PBWMode.deg h; rw [hjdeg] at this; simp [z] at this
    have h_count_z : w'.count z = w.count z + 1 := by
      have hz_cnt := DFunLike.congr_fun hw'_multi z
      simp only [Multiset.toFinsupp_apply, Finsupp.coe_add,
        Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hz_cnt
      rw [Multiset.coe_count, Finsupp.single_eq_of_ne hz_ne_wj, Finsupp.single_eq_same,
        Nat.sub_zero] at hz_cnt
      omega
    have hsort_eq : (w : Multiset (PBWMode Sl2ComplDeg)) = α.toMultiset :=
      Multiset.sort_eq α.toMultiset (· ≤ ·)
    have hα_z_w : α z = w.count z := by
      rw [← Finsupp.count_toMultiset, ← hsort_eq, Multiset.coe_count]
    omega

private lemma coeff_promoted_term_hDeg (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (α : PBWMode Sl2ComplDeg →₀ ℕ) (k n₀ : ℤ)
    (j : Fin (α.toMultiset.sort (· ≤ ·)).length)
    (hjdeg : ((α.toMultiset.sort (· ≤ ·)).get j).deg = .hDeg) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      (sl2Monomial Φ hΦ hΦs ((α.toMultiset.sort (· ≤ ·)).take j) •
        (UniversalEnvelopingAlgebra.ι ℂ
            ⁅eLoop Φ hΦ hΦs k,
              (affineSl2ComplBasis Φ hΦ hΦs ((α.toMultiset.sort (· ≤ ·)).get j) :
                AffineSl2 Φ hΦ hΦs)⁆ •
          (sl2Monomial Φ hΦ hΦs ((α.toMultiset.sort (· ≤ ·)).drop (j + 1)) •
            whittakerGen (affineSl2Subalg Φ hΦ hΦs)
              (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))))
      (α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1) =
      if (α.toMultiset.sort (· ≤ ·)).get j = ⟨.fDeg, n₀⟩ then 1 else 0 := by
  let w := α.toMultiset.sort (· ≤ ·)
  change (w.get j).deg = .hDeg at hjdeg
  let γ₀ : PBWMode Sl2ComplDeg →₀ ℕ :=
    α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1
  have hγ₀_hLen : hLen γ₀ = hLen α + 1 := hLen_promote_fMode α k n₀
  have ⟨hγ₀_fle, hγ₀_fge⟩ : fLen γ₀ ≤ fLen α ∧ fLen α ≤ fLen γ₀ + 1 :=
    fLen_promote_fMode_bounds α k n₀
  have hw_split : w = w.take j ++ w.get j :: w.drop (j + 1) := by simp
  have hcount_f : fLen α = wordFLen (w.take j) +
      (if (w.get j).deg = .fDeg then 1 else 0) + wordFLen (w.drop (j + 1)) := by
    rw [← wordFLen_sort α]; change wordFLen w = _; conv_lhs => rw [hw_split]
    simp only [wordFLen, List.countP_append, List.countP_cons, decide_eq_true_eq]; omega
  have hcount_h : hLen α = wordHLen (w.take j) +
      (if (w.get j).deg = .hDeg then 1 else 0) + wordHLen (w.drop (j + 1)) := by
    rw [← wordHLen_sort α]; change wordHLen w = _; conv_lhs => rw [hw_split]
    simp only [wordHLen, List.countP_append, List.countP_cons, decide_eq_true_eq]; omega
  have hj_eq : w.get j = ⟨.hDeg, (w.get j).mode⟩ := PBWMode.ext hjdeg rfl
  have hj_ne : w.get j ≠ ⟨.fDeg, n₀⟩ := fun h ↦ by
    have := congrArg PBWMode.deg h; rw [hjdeg] at this; simp at this
  change ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
    (sl2Monomial Φ hΦ hΦs (w.take j) •
      (UniversalEnvelopingAlgebra.ι ℂ
          ⁅eLoop Φ hΦ hΦs k,
            (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆ •
        (sl2Monomial Φ hΦ hΦs (w.drop (j + 1)) •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))))) γ₀ =
    if w.get j = ⟨.fDeg, n₀⟩ then 1 else 0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
  have hbr : ⁅eLoop Φ hΦ hΦs k,
      (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆ =
      (-2 : ℂ) • eLoop Φ hΦ hΦs (k + (w.get j).mode) := by
    rw [hj_eq, coe_affineSl2ComplBasis_hDeg, lie_eLoop_hLoop]
  rw [hbr, iota_smul, uea_c_smul_smul, ← complex_smul_uea_comm, repr_smul_complex,
    Finsupp.smul_apply, smul_eq_mul]
  by_contra hne0
  have hsplit : UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs (k + (w.get j).mode)) =
      (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs (k + (w.get j).mode)) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
          (φ (LaurentPolynomial.T (k + (w.get j).mode)))) +
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
        (φ (LaurentPolynomial.T (k + (w.get j).mode))) := (sub_add_cancel _ _).symm
  have hmem_supp := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne0)
  rw [hsplit, uea_add_smul, algebraMap_smul, uea_smul_add, repr_add] at hmem_supp
  rcases mem_support_repr_add Φ hΦ hΦs hmem_supp with ha | hb
  · rw [eq_sum_affineSl2PBWBasis Φ hΦ hΦs φ kDot
      ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs (k + (w.get j).mode)) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
            (φ (LaurentPolynomial.T (k + (w.get j).mode)))) •
        (sl2Monomial Φ hΦ hΦs (w.drop (j + 1)) •
          whittakerGen (affineSl2Subalg Φ hΦ hΦs)
            (affineSl2WhittakerFun Φ hΦ hΦs φ kDot))),
      uea_finset_smul_sum, repr_sum] at ha
    obtain ⟨μ, hμ, ha_μ⟩ := mem_support_finset_sum ha
    rw [← complex_smul_uea_comm, repr_smul_complex] at ha_μ
    have ha_μ' := mem_support_repr_smul Φ hΦ hΦs ha_μ
    have hμ_spec := shifted_eLoop_smul_word_spec Φ hΦ hΦs φ kDot
      (w.drop (j + 1)) (k + (w.get j).mode) μ hμ
    have ha_μ'' := mem_support_repr_congr Φ hΦ hΦs
      (sl2Monomial_smul_affineSl2PBWBasis Φ hΦ hΦs φ kDot (w.take j) μ) ha_μ'
    have hsort_t := word_sort_sl2_invariant Φ hΦ hΦs φ kDot
      (w.take j ++ μ.toMultiset.sort (· ≤ ·)).length
      (w.take j ++ μ.toMultiset.sort (· ≤ ·)) le_rfl γ₀ ha_μ''
    have hsort_f : fLen γ₀ = wordFLen (w.take j) + fLen μ := by
      have h := hsort_t.1; rw [wordFLen_append, wordFLen_sort] at h; exact h
    have hsort_h : hLen γ₀ ≤ wordHLen (w.take j) + hLen μ := by
      have h := hsort_t.2.1; rw [wordHLen_append, wordHLen_sort] at h; exact h
    have hμ_f : fLen μ ≤ wordFLen (w.drop (j + 1)) := hμ_spec.1.1
    simp only [hjdeg, reduceCtorEq, ↓reduceIte, add_zero] at hcount_f
    have hμ_h_le : hLen μ ≤ wordHLen (w.drop (j + 1)) + 1 := by
      rcases Nat.eq_or_lt_of_le hμ_f with hfeq | hflt
      · obtain ⟨hh, _⟩ := hμ_spec.2.1 hfeq; omega
      · change fLen α ≤ fLen γ₀ + 1 at hγ₀_fge
        obtain ⟨hh, _⟩ := hμ_spec.2.2 (by omega); exact hh
    simp only [hjdeg, ↓reduceIte] at hcount_h; omega
  · rw [← complex_smul_uea_comm] at hb
    have hb' := mem_support_repr_congr Φ hΦ hΦs
      (congrArg (φ (LaurentPolynomial.T (k + (w.get j).mode)) • ·)
        (sl2Monomial_append_smul Φ hΦ hΦs φ kDot (w.take j) (w.drop (j + 1)))) hb
    rw [repr_smul_complex] at hb'
    have hsort_rem := word_sort_sl2_invariant Φ hΦ hΦs φ kDot
      (w.take j ++ w.drop (j + 1)).length (w.take j ++ w.drop (j + 1)) le_rfl γ₀
      (mem_support_repr_smul Φ hΦ hΦs hb')
    have hrem_h : hLen γ₀ ≤ wordHLen (w.take j ++ w.drop (j + 1)) := hsort_rem.2.1
    simp only [wordHLen, List.countP_append, hjdeg, ↓reduceIte] at hcount_h hrem_h ⊢; omega

/-- Exact multiplicity coefficient of the leading `h`-promoted term when `n₀` is the unique
`f`-mode of `α` producing `k + n₀`. -/
theorem coeff_promoted_fMode_of_unique (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    (α : PBWMode Sl2ComplDeg →₀ ℕ) (k n₀ : ℤ)
    (huniq : ∀ n : ℤ, ⟨.fDeg, n⟩ ∈ α.support → k + n = k + n₀ → n = n₀) :
    ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
      ((UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
            (φ (LaurentPolynomial.T k))) •
        affineSl2PBWBasis Φ hΦ hΦs φ kDot α))
      (α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1) =
      (α ⟨.fDeg, n₀⟩ : ℂ) := by
  rw [affineSl2PBWBasis_apply, ← affineSl2WhittakerFun_apply_eLoop Φ hΦ hΦs φ kDot k,
    shifted_smul_pbwMonomial (affineSl2Subalg Φ hΦ hΦs)
      (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
      (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs))
      (eLoop_mem_affineSl2Subalg Φ hΦ hΦs k), repr_sum, finsupp_finset_sum_apply]
  let w := α.toMultiset.sort (· ≤ ·)
  have hterm : ∀ j : Fin w.length,
      ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr
        (pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
          (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ
              ⁅eLoop Φ hΦ hΦs k,
                (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆ •
            (pbwMonomial ℂ (AffineSl2 Φ hΦ hΦs)
              (fun i ↦ (affineSl2ComplBasis Φ hΦ hΦs i : AffineSl2 Φ hΦ hΦs)) (w.drop (j + 1)) •
              whittakerGen (affineSl2Subalg Φ hΦ hΦs)
                (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)))))
        (α - Finsupp.single ⟨.fDeg, n₀⟩ 1 + Finsupp.single ⟨.hDeg, k + n₀⟩ 1) =
        if w.get j = ⟨.fDeg, n₀⟩ then 1 else 0 := fun j ↦ by
    simp only [← sl2Monomial_eq_pbwMonomial]
    cases hjdeg : (w.get j).deg
    · exact coeff_promoted_term_fDeg Φ hΦ hΦs φ kDot α k n₀ huniq j hjdeg
    · exact coeff_promoted_term_hDeg Φ hΦ hΦs φ kDot α k n₀ j hjdeg
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  have hsum_count : (∑ j : Fin w.length, if w.get j = ⟨.fDeg, n₀⟩ then (1 : ℂ) else 0) =
      ((w.count ⟨.fDeg, n₀⟩ : ℕ) : ℂ) := by
    induction w with
    | nil => simp
    | cons a as ihas =>
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, List.count_cons]
      simp only [List.get_eq_getElem] at ihas; rw [ihas]; split_ifs with ha
      · subst ha; simp [add_comm]
      · simp [ha]
  rw [hsum_count]
  have hcount_α : w.count ⟨.fDeg, n₀⟩ = α ⟨.fDeg, n₀⟩ := by
    dsimp only [w]; rw [← Finsupp.count_toMultiset, ← Multiset.coe_count, Multiset.sort_eq]
  rw [hcount_α]

private lemma foldl_lie_smul_sl2 (l : List (PBWMode Sl2ComplDeg)) (c : ℂ)
    (z : AffineSl2 Φ hΦ hΦs) :
    l.foldl (fun acc y ↦ ⁅acc, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆) (c • z) =
      c • l.foldl (fun acc y ↦ ⁅acc, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆) z := by
  induction l generalizing z with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, smul_lie, ih]

private lemma foldl_eLoop_mem_subalg :
    ∀ (l : List (PBWMode Sl2ComplDeg)), (∀ y ∈ l, y.deg = .hDeg) → ∀ (k : ℤ),
      l.foldl (fun acc y ↦ ⁅acc, (affineSl2ComplBasis Φ hΦ hΦs y : AffineSl2 Φ hΦ hΦs)⁆)
        (eLoop Φ hΦ hΦs k) ∈ affineSl2Subalg Φ hΦ hΦs
  | [], _, k => eLoop_mem_affineSl2Subalg Φ hΦ hΦs k
  | y :: ys, hl, k => by
    have hy : y = ⟨.hDeg, y.mode⟩ := PBWMode.ext (hl y (List.mem_cons_self ..)) rfl
    simp only [List.foldl_cons]; rw [hy, coe_affineSl2ComplBasis_hDeg, lie_eLoop_hLoop,
      foldl_lie_smul_sl2]
    exact Submodule.smul_mem (affineSl2Subalg Φ hΦ hΦs : Submodule ℂ (AffineSl2 Φ hΦ hΦs)) _
      (foldl_eLoop_mem_subalg ys (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)) (k + y.mode))

private lemma fin_sum_list_get_eq_finsupp_sum {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (w : List α) (f : α → M) : (∑ j : Fin w.length, f (w.get j)) =
      ∑ p ∈ (Multiset.toFinsupp (w : Multiset α)).support,
        (Multiset.toFinsupp (w : Multiset α) p) • f p := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero]
  | cons a as ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
    simp only [List.get_eq_getElem] at ih; rw [ih]
    let s := Multiset.toFinsupp (as : Multiset α)
    have hcons : Multiset.toFinsupp ((a :: as : List α) : Multiset α) = Finsupp.single a 1 + s := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    rw [hcons]
    have hsupp : (Finsupp.single a 1 + s).support = insert a s.support := by
      ext q; simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply, Finset.mem_insert]
      by_cases haq : a = q
      · subst haq; simp
      · simp [haq, Ne.symm haq]
    rw [hsupp]
    by_cases ha : a ∈ s.support
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, add_smul, one_smul, add_assoc]
      refine congrArg (fun z ↦ f a + (s a • f a + z)) (Finset.sum_congr rfl fun x hx ↦ ?_)
      simp [s, Multiset.toFinsupp_apply, (Finset.mem_erase.mp hx).1.symm]
    · rw [Finset.sum_insert ha]; have ha0 : s a = 0 := Finsupp.notMem_support_iff.mp ha
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ha0, add_zero, one_smul]
      congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have haq : a ≠ q := fun h ↦ ha (h ▸ hq); simp [s, Multiset.toFinsupp_apply, haq]

/-- Exact action of $(\mathrm{e} \otimes t^k - \phi(t^k))$ on any $\mathrm{h}$-only PBW basis
element $B(\alpha)$ ($\mathrm{lth}_{\mathrm{f}}(\alpha) = 0$). -/
theorem shifted_eLoop_smul_pbwBasis_hOnly (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (kDot : ℂ)
    {α : PBWMode Sl2ComplDeg →₀ ℕ} (hαf : fLen α = 0) (k : ℤ) :
    ∃ err : UniversalWhittakerModule (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot),
      (∀ β ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr err).support, lth β + 1 < lth α) ∧
      (UniversalEnvelopingAlgebra.ι ℂ (eLoop Φ hΦ hΦs k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (AffineSl2 Φ hΦ hΦs))
            (φ (LaurentPolynomial.T k))) •
        affineSl2PBWBasis Φ hΦ hΦs φ kDot α =
        (-2 : ℂ) •
          (∑ p ∈ α.support,
            ((α p : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
              affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1)) + err := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_f : wordFLen w = 0 := by rw [wordFLen_sort, hαf]
  have hw_hdeg : ∀ y ∈ w, y.deg = .hDeg := fun y hy ↦ by
    cases h : y.deg
    · have : 1 ≤ wordFLen w := List.countP_pos_iff.mpr ⟨y, hy, by simp [h]⟩; omega
    · rfl
  obtain ⟨err, herr_mem, heq⟩ := shifted_smul_pbwMonomial_eq_sum_add_pbwSpanLt
    (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
    (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs) (affineSl2ComplBasis Φ hΦ hΦs)
    (affineSl2SubalgBasis Φ hΦ hΦs) (eLoop_mem_affineSl2Subalg Φ hΦ hΦs k) w
    (fun l hl ↦ foldl_eLoop_mem_subalg Φ hΦ hΦs l (fun y hy ↦ hw_hdeg y (hl.mem hy)) k)
  rw [affineSl2WhittakerFun_apply_eLoop, ← affineSl2PBWBasis_apply] at heq
  refine ⟨err, ?_, ?_⟩
  · intro β hβ
    have hall : ∀ v ∈ pbwSpanLt (affineSl2Subalg Φ hΦ hΦs)
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot) (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs)
        (affineSl2ComplBasis Φ hΦ hΦs) (affineSl2SubalgBasis Φ hΦ hΦs) (w.length - 1),
        ∀ γ ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr v).support, lth γ < w.length - 1 := by
      intro v hv
      refine pbwSpanLt_induction _ _ _ _ _
        (p := fun u ↦ ∀ γ ∈ ((affineSl2PBWBasis Φ hΦ hΦs φ kDot).repr u).support,
          lth γ < w.length - 1)
        (fun γ hγ_lt μ hμ ↦
          (mem_support_repr_self (affineSl2PBWBasis Φ hΦ hΦs φ kDot) γ μ hμ) ▸ hγ_lt)
        (by simp)
        (fun u₁ u₂ h1 h2 γ hγ ↦ by
          rw [repr_add] at hγ; rcases mem_support_repr_add Φ hΦ hΦs hγ with g1 | g2
          · exact h1 γ g1
          · exact h2 γ g2)
        (fun c u h1 γ hγ ↦ by
          rw [repr_smul_complex] at hγ; exact h1 γ (mem_support_repr_smul Φ hΦ hΦs hγ)) hv
    have herr_lt := hall err herr_mem β hβ
    have hw_len : w.length = lth α := by
      rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]; rfl
    omega
  · rw [heq]; congr 1
    have hj_mem : ∀ j : Fin w.length,
        ⁅eLoop Φ hΦ hΦs k, (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆ ∈
          affineSl2Subalg Φ hΦ hΦs := fun j ↦ by
      simpa only [List.foldl_cons, List.foldl_nil] using foldl_eLoop_mem_subalg Φ hΦ hΦs [w.get j]
        (fun y hy ↦ hw_hdeg y (List.mem_singleton.mp hy ▸ List.get_mem w j)) k
    have hterm_j : ∀ j : Fin w.length,
        (affineSl2WhittakerFun Φ hΦ hΦs φ kDot).apply
            ⟨⁅eLoop Φ hΦ hΦs k,
              (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆, hj_mem j⟩ •
          pbwBasisVec (affineSl2Subalg Φ hΦ hΦs) (affineSl2WhittakerFun Φ hΦ hΦs φ kDot)
            (isCompl_affineSl2Compl_affineSl2Subalg Φ hΦ hΦs) (affineSl2ComplBasis Φ hΦ hΦs)
            (affineSl2SubalgBasis Φ hΦ hΦs) (Multiset.toFinsupp ((w.take j ++ w.drop (j + 1) :
              List (PBWMode Sl2ComplDeg)) : Multiset (PBWMode Sl2ComplDeg))) =
          ((-2 : ℂ) * φ (LaurentPolynomial.T (k + (w.get j).mode))) •
            affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single (w.get j) 1) := by
      intro j
      have hj_eq : w.get j = ⟨.hDeg, (w.get j).mode⟩ :=
        PBWMode.ext (hw_hdeg (w.get j) (List.get_mem w j)) rfl
      have hsub_elem : (⟨⁅eLoop Φ hΦ hΦs k,
          (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆, hj_mem j⟩ :
            affineSl2Subalg Φ hΦ hΦs) =
          (-2 : ℂ) • ⟨eLoop Φ hΦ hΦs (k + (w.get j).mode),
            eLoop_mem_affineSl2Subalg Φ hΦ hΦs _⟩ := by
        apply Subtype.ext
        change ⁅eLoop Φ hΦ hΦs k,
          (affineSl2ComplBasis Φ hΦ hΦs (w.get j) : AffineSl2 Φ hΦ hΦs)⁆ = _
        rw [hj_eq, coe_affineSl2ComplBasis_hDeg, lie_eLoop_hLoop]; simp
      rw [hsub_elem, WhittakerFunction.apply_smul, affineSl2WhittakerFun_apply_eLoop]
      have hrem : Multiset.toFinsupp ((w.take j ++ w.drop (j + 1) : List (PBWMode Sl2ComplDeg)) :
          Multiset (PBWMode Sl2ComplDeg)) = α - Finsupp.single (w.get j) 1 := by
        have hw_split : w = w.take j ++ w.get j :: w.drop (j + 1) := by simp
        have hperm_w : w.Perm (w.get j :: (w.take j ++ w.drop (j + 1))) :=
          (List.Perm.of_eq hw_split).trans List.perm_middle
        have hα_w : Multiset.toFinsupp (w : Multiset (PBWMode Sl2ComplDeg)) = α := toFinsupp_sort α
        have hms_w : (w : Multiset (PBWMode Sl2ComplDeg)) = ((w.take j ++ w.drop (j + 1) :
            List (PBWMode Sl2ComplDeg)) : Multiset (PBWMode Sl2ComplDeg)) + {w.get j} := by
          rw [Multiset.coe_eq_coe.mpr hperm_w, ← Multiset.cons_coe, ← Multiset.singleton_add,
            add_comm]
        rw [hms_w, map_add, Multiset.toFinsupp_singleton] at hα_w
        ext q; have hq := DFunLike.congr_fun hα_w q
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply] at hq ⊢; omega
      rw [hrem]; rfl
    have hdec_eq : (@instDecidableEqPBWMode Sl2ComplDeg instDecidableEqSl2ComplDeg) =
        (@instDecidableEqPBWMode Sl2ComplDeg (fun a b ↦ LinearOrder.toDecidableEq a b)) :=
      Subsingleton.elim _ _
    have htoFinsupp_w :
        @Multiset.toFinsupp _ (@instDecidableEqPBWMode Sl2ComplDeg instDecidableEqSl2ComplDeg)
          (w : Multiset (PBWMode Sl2ComplDeg)) = α := by
      ext p; rw [Multiset.toFinsupp_apply, ← Finsupp.count_toMultiset, Multiset.sort_eq]
    have hsum2 := @fin_sum_list_get_eq_finsupp_sum _ _
      (@instDecidableEqPBWMode Sl2ComplDeg instDecidableEqSl2ComplDeg) _ w
      (fun p ↦ ((-2 : ℂ) * φ (LaurentPolynomial.T (k + p.mode))) •
        affineSl2PBWBasis Φ hΦ hΦs φ kDot (α - Finsupp.single p 1))
    rw [← hdec_eq]; refine (Finset.sum_congr rfl fun j _ ↦ hterm_j j).trans (hsum2.trans ?_)
    rw [htoFinsupp_w, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ nsmul_c_smul_pbw Φ hΦ hΦs φ kDot (α p) (-2 : ℂ)
      (φ (LaurentPolynomial.T (k + p.mode))) (α - Finsupp.single p 1)

end AffineSl2Setup

end Papers.arxiv_2509_24574
