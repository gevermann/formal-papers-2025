module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.LatticeCount
public import Papers.arxiv_2506_23766.CarefreeLocal
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Carefree Sieve for Pure Quartic Triples

This module formalizes the analytic sieve half of Section 4 of Das–Kala–Mukhopadhyay–Ray
(`arXiv:2506.23766`) on top of the planar lattice counting results in `LatticeCount.lean` and the
local CRT / Euler product theory in `CarefreeLocal.lean`:

* Carefree, `n`-carefree, and prime-bad triple sets `carefreeTripleSet`, `nCarefreeTripleSet`,
  `primeBadTripleSet`, and `tailBadUnion`, together with finiteness and sieve inclusions.
* Proposition 4.8 (`abs_nCarefreeTripleSet_ncard_sub_le`, `tendsto_nCarefreeTripleSet_div`):
  lattice-point asymptotic for `n`-carefree triples in any residue class `τ : ZMod 32`.
* Lemma 4.9 (`card_primeBadTripleSet_le`, `primeBadTripleSet_eq_empty_of_gt`): uniform upper bound
  `O_{R₁, R₂}(N / ℓ^(4/3) + √N)` and vanishing cutoff `ℓ > max(R₂, √N)` for non-`ℓ`-carefree
  triples.
* Lemma 4.10 (`card_tailBadUnion_le`, `eventually_tailBadUnion_div_le`,
  `tendsto_tailPrimeRpowSum`): Chebyshev-based upper bound
  `O_{R₁, R₂}(∑_{ℓ > Y} ℓ^(-4/3) + 1 / log N)` for the sieve tail.
* Proposition 4.11 (`tendsto_carefreeTripleSet_div`): exact asymptotic density of carefree triples
  in every residue class `τ : ZMod 32` via inclusion-exclusion sandwiching as `Y → ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 4 of `Apr_14.tex` (`arXiv:2506.23766`): Proposition 4.8, Lemma 4.9, Lemma 4.10, and
  Proposition 4.11.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2506_23766

/-! ### Section 1: Carefree triple sets, finiteness, and sieve inclusions -/

/-- Carefree lattice triples `(a, b, c) ∈ R_{ℤ³}(N, R₁, R₂)` with `a * b^2 * c^3 ≡ τ (mod 32)`. -/
def carefreeTripleSet (τ : ZMod 32) (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t ∈ rLattice N R₁ R₂ |
      IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 * (t.2.2.natAbs : ZMod 32) ^ 3 = τ }

/-- Definitional unfolding of `carefreeTripleSet`. -/
theorem carefreeTripleSet_def (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    carefreeTripleSet τ N R₁ R₂ =
      { t ∈ rLattice N R₁ R₂ |
          IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
          (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
            (t.2.2.natAbs : ZMod 32) ^ 3 = τ } := by
  rfl

/-- Membership characterization for `carefreeTripleSet`. -/
@[simp]
theorem mem_carefreeTripleSet_iff (τ : ZMod 32) (N R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ carefreeTripleSet τ N R₁ R₂ ↔
      t ∈ rLattice N R₁ R₂ ∧
      IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
        (t.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  rfl

/-- `2`-carefree and `n`-carefree lattice triples in `R_{ℤ³}(N, R₁, R₂)` with
`a * b^2 * c^3 ≡ τ (mod 32)`. -/
def nCarefreeTripleSet (n : ℕ) (τ : ZMod 32) (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t ∈ rLattice N R₁ R₂ |
      IsPrimeCarefree 2 t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      IsNCarefree n t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 * (t.2.2.natAbs : ZMod 32) ^ 3 = τ }

/-- Definitional unfolding of `nCarefreeTripleSet`. -/
theorem nCarefreeTripleSet_def (n : ℕ) (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    nCarefreeTripleSet n τ N R₁ R₂ =
      { t ∈ rLattice N R₁ R₂ |
          IsPrimeCarefree 2 t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
          IsNCarefree n t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
          (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
            (t.2.2.natAbs : ZMod 32) ^ 3 = τ } := by
  rfl

/-- Membership characterization for `nCarefreeTripleSet`. -/
@[simp]
theorem mem_nCarefreeTripleSet_iff (n : ℕ) (τ : ZMod 32) (N R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ nCarefreeTripleSet n τ N R₁ R₂ ↔
      t ∈ rLattice N R₁ R₂ ∧
      IsPrimeCarefree 2 t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      IsNCarefree n t.1.natAbs t.2.1.natAbs t.2.2.natAbs ∧
      (t.1.natAbs : ZMod 32) * (t.2.1.natAbs : ZMod 32) ^ 2 *
        (t.2.2.natAbs : ZMod 32) ^ 3 = τ := by
  rfl

/-- Lattice triples in `R_{ℤ³}(N, R₁, R₂)` failing the `ℓ`-carefree condition. -/
def primeBadTripleSet (ℓ : ℕ) (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t ∈ rLattice N R₁ R₂ | ¬ IsPrimeCarefree ℓ t.1.natAbs t.2.1.natAbs t.2.2.natAbs }

/-- Definitional unfolding of `primeBadTripleSet`. -/
theorem primeBadTripleSet_def (ℓ : ℕ) (N R₁ R₂ : ℝ) :
    primeBadTripleSet ℓ N R₁ R₂ =
      { t ∈ rLattice N R₁ R₂ | ¬ IsPrimeCarefree ℓ t.1.natAbs t.2.1.natAbs t.2.2.natAbs } := by
  rfl

/-- Membership characterization for `primeBadTripleSet`. -/
@[simp]
theorem mem_primeBadTripleSet_iff (ℓ : ℕ) (N R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ primeBadTripleSet ℓ N R₁ R₂ ↔
      t ∈ rLattice N R₁ R₂ ∧ ¬ IsPrimeCarefree ℓ t.1.natAbs t.2.1.natAbs t.2.2.natAbs := by
  rfl

/-- Union of `primeBadTripleSet ℓ N R₁ R₂` over all primes `ℓ > Y`. -/
def tailBadUnion (Y : ℝ) (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  ⋃ (ℓ : ℕ) (_ : ℓ.Prime) (_ : Y < (ℓ : ℝ)), primeBadTripleSet ℓ N R₁ R₂

/-- Definitional unfolding of `tailBadUnion`. -/
theorem tailBadUnion_def (Y : ℝ) (N R₁ R₂ : ℝ) :
    tailBadUnion Y N R₁ R₂ =
      ⋃ (ℓ : ℕ) (_ : ℓ.Prime) (_ : Y < (ℓ : ℝ)), primeBadTripleSet ℓ N R₁ R₂ := by
  rfl

/-- Membership characterization for `tailBadUnion`. -/
@[simp]
theorem mem_tailBadUnion_iff (Y : ℝ) (N R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ tailBadUnion Y N R₁ R₂ ↔
      ∃ ℓ : ℕ, ℓ.Prime ∧ Y < (ℓ : ℝ) ∧ t ∈ primeBadTripleSet ℓ N R₁ R₂ := by
  simp only [tailBadUnion_def, Set.mem_iUnion, exists_prop]

/-- `carefreeTripleSet τ N R₁ R₂` is finite. -/
theorem finite_carefreeTripleSet (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    (carefreeTripleSet τ N R₁ R₂).Finite :=
  (finite_rLattice N R₁ R₂).subset fun _ ht ↦ ht.1

/-- `nCarefreeTripleSet n τ N R₁ R₂` is finite. -/
theorem finite_nCarefreeTripleSet (n : ℕ) (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    (nCarefreeTripleSet n τ N R₁ R₂).Finite :=
  (finite_rLattice N R₁ R₂).subset fun _ ht ↦ ht.1

/-- `primeBadTripleSet ℓ N R₁ R₂` is finite. -/
theorem finite_primeBadTripleSet (ℓ : ℕ) (N R₁ R₂ : ℝ) :
    (primeBadTripleSet ℓ N R₁ R₂).Finite :=
  (finite_rLattice N R₁ R₂).subset fun _ ht ↦ ht.1

/-- `tailBadUnion Y N R₁ R₂` is finite. -/
theorem finite_tailBadUnion (Y : ℝ) (N R₁ R₂ : ℝ) :
    (tailBadUnion Y N R₁ R₂).Finite :=
  (finite_rLattice N R₁ R₂).subset fun _ ht ↦ by
    rw [mem_tailBadUnion_iff] at ht
    rcases ht with ⟨_, _, _, hmem⟩
    exact hmem.1

/-- Every carefree triple is `2`-carefree and `n`-carefree for every `n`. -/
theorem carefreeTripleSet_subset_nCarefreeTripleSet (n : ℕ) (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    carefreeTripleSet τ N R₁ R₂ ⊆ nCarefreeTripleSet n τ N R₁ R₂ := by
  intro t ht
  rw [mem_carefreeTripleSet_iff] at ht
  rw [mem_nCarefreeTripleSet_iff, isNCarefree_iff]
  have hall := (isCarefree_iff_forall_prime _ _ _).mp ht.2.1
  exact ⟨ht.1, hall 2 Nat.prime_two, fun ℓ hℓ _ ↦ hall ℓ hℓ, ht.2.2⟩

/-- Product of all odd primes up to `Y`. -/
def oddPrimeProd (Y : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, p

/-- Definitional unfolding of `oddPrimeProd`. -/
theorem oddPrimeProd_def (Y : ℕ) :
    oddPrimeProd Y = ∏ p ∈ (Finset.Icc 3 Y).filter Nat.Prime, p := by
  rfl

/-- `oddPrimeProd Y` is odd for every `Y`. -/
theorem odd_oddPrimeProd (Y : ℕ) : Odd (oddPrimeProd Y) := by
  rw [oddPrimeProd_def]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hodd
      rw [Finset.prod_insert has]
      exact (hodd a (Finset.mem_insert_self a s)).mul
        (ih fun p hp ↦ hodd p (Finset.mem_insert_of_mem hp))
  refine haux _ fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exact hp.2.odd_of_ne_two (by omega)

/-- `oddPrimeProd Y` is squarefree for every `Y`. -/
theorem squarefree_oddPrimeProd (Y : ℕ) : Squarefree (oddPrimeProd Y) := by
  rw [oddPrimeProd_def]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hp
      rw [Finset.prod_insert has]
      have ha : a.Prime := hp a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, p.Prime := fun p hmem ↦ hp p (Finset.mem_insert_of_mem hmem)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hmem ↦
          (Nat.coprime_primes ha (hs p hmem)).mpr (fun heq ↦ has (heq ▸ hmem))
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, ha.squarefree, ih hs⟩
  exact haux _ fun p hp ↦ (Finset.mem_filter.mp hp).2

/-- The prime factors of `oddPrimeProd Y` are precisely the primes in `[3, Y]`. -/
theorem primeFactors_oddPrimeProd (Y : ℕ) :
    (oddPrimeProd Y).primeFactors = (Finset.Icc 3 Y).filter Nat.Prime := by
  rw [oddPrimeProd_def]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).primeFactors = s := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hp
      have ha : a.Prime := hp a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, p.Prime := fun p hmem ↦ hp p (Finset.mem_insert_of_mem hmem)
      have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hmem ↦ (hs p hmem).ne_zero
      rw [Finset.prod_insert has, Nat.primeFactors_mul ha.ne_zero hprod_ne,
        ha.primeFactors, ih hs]
      ext x; simp
  exact haux _ fun p hp ↦ (Finset.mem_filter.mp hp).2

/-- Inclusion-exclusion upper inclusion for the carefree sieve at cutoff `Y`. -/
theorem nCarefreeTripleSet_subset_carefree_union_tailBad (Y : ℕ) (τ : ZMod 32) (N R₁ R₂ : ℝ) :
    nCarefreeTripleSet (oddPrimeProd Y) τ N R₁ R₂ ⊆
      carefreeTripleSet τ N R₁ R₂ ∪ tailBadUnion (Y : ℝ) N R₁ R₂ := by
  intro t ht
  rw [mem_nCarefreeTripleSet_iff, isNCarefree_iff] at ht
  rcases ht with ⟨hlat, h2, hn, hτ⟩
  by_cases hcf : IsCarefree t.1.natAbs t.2.1.natAbs t.2.2.natAbs
  · exact Or.inl ⟨hlat, hcf, hτ⟩
  · right
    rw [isCarefree_iff_forall_prime] at hcf
    push Not at hcf
    rcases hcf with ⟨ℓ, hℓ, hbad⟩
    have hℓ_ne2 : ℓ ≠ 2 := fun h ↦ hbad (h ▸ h2)
    have hℓ_ge3 : 3 ≤ ℓ := by
      have := hℓ.two_le
      omega
    have hYlt : Y < ℓ := by
      by_contra hle
      push Not at hle
      have hmem : ℓ ∈ (Finset.Icc 3 Y).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_ge3, hle⟩, hℓ⟩
      exact hbad (hn ℓ hℓ (by rw [oddPrimeProd_def]; exact Finset.dvd_prod_of_mem _ hmem))
    rw [mem_tailBadUnion_iff]
    exact ⟨ℓ, hℓ, by exact_mod_cast hYlt, hlat, hbad⟩

/-! ### Section 2: Proposition 4.8 (`n`-carefree lattice count asymptotic) -/

private lemma ncard_biUnion_finset_eq {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hEq : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x := by ext y; simp
    have hdisj' : Disjoint (f a) (⋃ x ∈ t, f x) := by
      rw [Set.disjoint_iUnion_right]; intro x
      rw [Set.disjoint_iUnion_right]; intro hxt
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxt)) (fun h ↦ hat (h ▸ hxt))
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a t)
    have hft : (⋃ x ∈ t, f x).Finite :=
      t.finite_toSet.biUnion fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
    rw [hEq, Set.ncard_union_eq hdisj' hfa hft]
    congr 1
    exact ih (hdisj.subset (by simp)) (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))

private def residueSlice (q : ℕ) (M R₁ : ℝ) (z : ZMod q × ZMod q) : Set (ℤ × ℤ) :=
  { p ∈ sLattice M R₁ | (p.1.natAbs : ZMod q) = z.1 ∧ (p.2.natAbs : ZMod q) = z.2 }

private lemma finite_residueSlice (q : ℕ) (M R₁ : ℝ) (z : ZMod q × ZMod q) :
    (residueSlice q M R₁ z).Finite :=
  (finite_sLattice M R₁).subset fun _ hp ↦ hp.1

private lemma nCarefreeTripleSet_ncard_eq_sum {n : ℕ} (hn : n ≠ 0) (τ : ZMod 32)
    (N R₁ R₂ : ℝ) :
    (nCarefreeTripleSet n τ N R₁ R₂).ncard =
      ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, ∑ z ∈ omegaFiber n τ b,
        (residueSlice (32 * n ^ 2) (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z).ncard := by
  let q : ℕ := 32 * n ^ 2
  let f : ℕ → ℤ × ℤ → ℤ × ℤ × ℤ := fun b p ↦ (p.1, (b : ℤ), p.2)
  have hf_inj : ∀ b : ℕ, Function.Injective (f b) := by
    intro b p₁ p₂ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  let fibSet : ℕ → Set (ℤ × ℤ) := fun b ↦
    ⋃ z ∈ omegaFiber n τ b, residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z
  have heq : nCarefreeTripleSet n τ N R₁ R₂ =
      ⋃ b ∈ Finset.Icc 1 ⌊R₂⌋₊, f b '' fibSet b := by
    ext ⟨a, b, c⟩
    simp only [mem_nCarefreeTripleSet_iff, mem_rLattice_iff, Set.mem_iUnion, Finset.mem_Icc,
      Set.mem_image, fibSet, residueSlice, mem_sLattice_iff, f, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb1, hc, hprod, hca, haR, hbR⟩, h2, hncf, hτ⟩
      have hb_pos : (1 : ℤ) ≤ b := by exact_mod_cast hb1
      have hbn : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      have hbabs : b.natAbs = b.toNat := by omega
      have hcast : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hbn
      have hb0 : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      refine ⟨b.toNat, ⟨by omega, Nat.le_floor (by linarith)⟩, (a, c),
        ⟨((a.natAbs : ZMod q), (c.natAbs : ZMod q)), ?_, ⟨⟨ha, hc, ?_, hca, haR⟩, rfl, rfl⟩⟩,
        rfl, hbn, rfl⟩
      · exact (mem_omegaFiber_natCast_iff hn τ a.natAbs b.toNat c.natAbs).mpr
          ⟨hbabs ▸ h2, hbabs ▸ hncf, hbabs ▸ hτ⟩
      · rw [hcast, lt_div_iff₀ hb0]; linarith
    · rintro ⟨k, ⟨hk1, hkR⟩, ⟨a', c'⟩, ⟨z, hz, ⟨⟨ha', hc', hprod, hca, haR⟩, hz1, hz3⟩⟩,
        rfl, rfl, rfl⟩
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hR2_nn : 0 ≤ R₂ := by
        by_contra hlt; push Not at hlt
        have hfl : ⌊R₂⌋₊ = 0 := Nat.floor_of_nonpos hlt.le
        omega
      have hkR' : (k : ℝ) ≤ R₂ := (Nat.le_floor_iff hR2_nn).mp hkR
      have hk_pos : 0 < (k : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      rw [lt_div_iff₀ hk_pos] at hprod
      have hz' : ((a'.natAbs : ZMod q), (c'.natAbs : ZMod q)) ∈ omegaFiber n τ k := by
        rwa [hz1, hz3]
      obtain ⟨h2, hncf, hτ⟩ := (mem_omegaFiber_natCast_iff hn τ a'.natAbs k c'.natAbs).mp hz'
      refine ⟨⟨ha', by exact_mod_cast hk1, hc', ?_, hca, haR, by exact_mod_cast hkR'⟩,
        by simpa using h2, by simpa using hncf, by simpa using hτ⟩
      have hcast : ((k : ℤ) : ℝ) = (k : ℝ) := by simp
      rw [hcast]; linarith
  rw [heq]
  have hdisj_b : (Finset.Icc 1 ⌊R₂⌋₊ : Set ℕ).PairwiseDisjoint (fun b ↦ f b '' fibSet b) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨p₁, _, rfl⟩ ⟨p₂, _, hp₂⟩
    simp only [f, Prod.mk.injEq] at hp₂
    exact hne (Int.ofNat.inj hp₂.2.1.symm)
  have hfin_b : ∀ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (f b '' fibSet b).Finite := fun b _ ↦
    ((omegaFiber n τ b).finite_toSet.biUnion fun z _ ↦ finite_residueSlice q _ R₁ z).image _
  rw [ncard_biUnion_finset_eq _ _ hdisj_b hfin_b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Set.ncard_image_of_injective _ (hf_inj b)]
  have hdisj_z : (omegaFiber n τ b : Set (ZMod q × ZMod q)).PairwiseDisjoint
      (fun z ↦ residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨_, h1a, h1c⟩ ⟨_, h2a, h2c⟩
    exact hne (Prod.ext (h1a.symm.trans h2a) (h1c.symm.trans h2c))
  exact ncard_biUnion_finset_eq _ _ hdisj_z (fun z _ ↦ finite_residueSlice q _ R₁ z)

private lemma abs_residueSlice_ncard_sub_le {q : ℕ} (hq : 0 < q) {M R₁ : ℝ}
    (hM : 0 ≤ M) (hR₁ : 1 ≤ R₁) (z : ZMod q × ZMod q) :
    |((residueSlice q M R₁ z).ncard : ℝ) - (M / (q : ℝ) ^ 2 / 2) * Real.log R₁| ≤
      66 * (R₁ * Real.sqrt M + R₁ * Real.log R₁ + R₁) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  set z₁ : ℕ := z.1.val
  set z₃ : ℕ := z.2.val
  have hz₁_lt : z₁ < q := z.1.val_lt
  have hz₃_lt : z₃ < q := z.2.val_lt
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(z₁ : ℝ) / (q : ℝ), (z₃ : ℝ) / (q : ℝ)]
  have hu0 : u 0 = (z₁ : ℝ) / (q : ℝ) := by simp [u]
  have hu1 : u 1 = (z₃ : ℝ) / (q : ℝ) := by simp [u]
  have hu0_nn : 0 ≤ u 0 := by rw [hu0]; positivity
  have hu1_nn : 0 ≤ u 1 := by rw [hu1]; positivity
  have hu0_lt1 : u 0 < 1 := by
    rw [hu0, div_lt_one hq0]; exact_mod_cast hz₁_lt
  have hu1_lt1 : u 1 < 1 := by
    rw [hu1, div_lt_one hq0]; exact_mod_cast hz₃_lt
  let T₀ : Set (ℤ × ℤ) :=
    { p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ sRegion (M / (q : ℝ) ^ 2) R₁ }
  let T₁ : Set (ℤ × ℤ) :=
    { p : ℤ × ℤ |
        1 / (q : ℝ) ≤ (p.1 : ℝ) + u 0 ∧ 1 / (q : ℝ) ≤ (p.2 : ℝ) + u 1 ∧
        ((p.1 : ℝ) + u 0) * ((p.2 : ℝ) + u 1) < M / (q : ℝ) ^ 2 ∧
        (p.2 : ℝ) + u 1 ≤ (p.1 : ℝ) + u 0 ∧
        (p.1 : ℝ) + u 0 ≤ R₁ * ((p.2 : ℝ) + u 1) }
  let g : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((q : ℤ) * p.1 + (z₁ : ℤ), (q : ℤ) * p.2 + (z₃ : ℤ))
  have hg_inj : Function.Injective g := by
    intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    simp only [g, Prod.mk.injEq] at h
    have hqZ : (q : ℤ) ≠ 0 := by omega
    exact Prod.ext (mul_left_cancel₀ hqZ (by linarith)) (mul_left_cancel₀ hqZ (by linarith))
  have himg : g '' T₁ = residueSlice q M R₁ z := by
    ext ⟨a, c⟩
    simp only [Set.mem_image, T₁, residueSlice, mem_sLattice_iff,
      Set.mem_ofPred_eq, g, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a', c', ⟨h1, h2, h3, h4, h5⟩, rfl, rfl⟩
      have hx : (((q : ℤ) * a' + (z₁ : ℤ) : ℤ) : ℝ) = (q : ℝ) * ((a' : ℝ) + u 0) := by
        push_cast; rw [hu0]; field_simp [hq0.ne']
      have hy : (((q : ℤ) * c' + (z₃ : ℤ) : ℤ) : ℝ) = (q : ℝ) * ((c' : ℝ) + u 1) := by
        push_cast; rw [hu1]; field_simp [hq0.ne']
      have h1' : (1 : ℝ) ≤ (((q : ℤ) * a' + (z₁ : ℤ) : ℤ) : ℝ) := by
        rw [hx]; have := (div_le_iff₀ hq0).mp h1; linarith
      have h2' : (1 : ℝ) ≤ (((q : ℤ) * c' + (z₃ : ℤ) : ℤ) : ℝ) := by
        rw [hy]; have := (div_le_iff₀ hq0).mp h2; linarith
      have h3' : (((q : ℤ) * a' + (z₁ : ℤ) : ℤ) : ℝ) *
          (((q : ℤ) * c' + (z₃ : ℤ) : ℤ) : ℝ) < M := by
        rw [hx, hy]
        have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
        have hlt := (lt_div_iff₀ hq2).mp h3
        linarith
      have h4' : (((q : ℤ) * c' + (z₃ : ℤ) : ℤ) : ℝ) ≤
          (((q : ℤ) * a' + (z₁ : ℤ) : ℤ) : ℝ) := by
        rw [hx, hy]; exact mul_le_mul_of_nonneg_left h4 hq0.le
      have h5' : (((q : ℤ) * a' + (z₁ : ℤ) : ℤ) : ℝ) ≤
          R₁ * (((q : ℤ) * c' + (z₃ : ℤ) : ℤ) : ℝ) := by
        rw [hx, hy]
        have := mul_le_mul_of_nonneg_left h5 hq0.le; linarith
      have ha_nn : 0 ≤ (q : ℤ) * a' + (z₁ : ℤ) := by
        have : (1 : ℤ) ≤ (q : ℤ) * a' + (z₁ : ℤ) := by exact_mod_cast h1'
        omega
      have hc_nn : 0 ≤ (q : ℤ) * c' + (z₃ : ℤ) := by
        have : (1 : ℤ) ≤ (q : ℤ) * c' + (z₃ : ℤ) := by exact_mod_cast h2'
        omega
      have hmod_a : (((q : ℤ) * a' + (z₁ : ℤ)).natAbs : ZMod q) = z.1 := by
        have habs : ((((q : ℤ) * a' + (z₁ : ℤ)).natAbs : ℕ) : ℤ) = (q : ℤ) * a' + (z₁ : ℤ) :=
          Int.natAbs_of_nonneg ha_nn
        calc (((q : ℤ) * a' + (z₁ : ℤ)).natAbs : ZMod q)
            = (((((q : ℤ) * a' + (z₁ : ℤ)).natAbs : ℕ) : ℤ) : ZMod q) := by simp
          _ = (((q : ℤ) * a' + (z₁ : ℤ) : ℤ) : ZMod q) := by rw [habs]
          _ = (q : ZMod q) * (a' : ZMod q) + (z₁ : ZMod q) := by
              rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          _ = z.1 := by simp [z₁]
      have hmod_c : (((q : ℤ) * c' + (z₃ : ℤ)).natAbs : ZMod q) = z.2 := by
        have habs : ((((q : ℤ) * c' + (z₃ : ℤ)).natAbs : ℕ) : ℤ) = (q : ℤ) * c' + (z₃ : ℤ) :=
          Int.natAbs_of_nonneg hc_nn
        calc (((q : ℤ) * c' + (z₃ : ℤ)).natAbs : ZMod q)
            = (((((q : ℤ) * c' + (z₃ : ℤ)).natAbs : ℕ) : ℤ) : ZMod q) := by simp
          _ = (((q : ℤ) * c' + (z₃ : ℤ) : ℤ) : ZMod q) := by rw [habs]
          _ = (q : ZMod q) * (c' : ZMod q) + (z₃ : ZMod q) := by
              rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          _ = z.2 := by simp [z₃]
      exact ⟨⟨h1', h2', h3', h4', h5'⟩, hmod_a, hmod_c⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hz1, hz3⟩
      have ha_pos : (1 : ℤ) ≤ a := by exact_mod_cast h1
      have hc_pos : (1 : ℤ) ≤ c := by exact_mod_cast h2
      have ha_mod : a.natAbs % q = z₁ := by
        rw [← ZMod.val_natCast (n := q) a.natAbs, hz1]
      have hc_mod : c.natAbs % q = z₃ := by
        rw [← ZMod.val_natCast (n := q) c.natAbs, hz3]
      have ha_eq : (q : ℤ) * ((a.natAbs / q : ℕ) : ℤ) + (z₁ : ℤ) = a := by
        have hdiv : q * (a.natAbs / q) + z₁ = a.natAbs := by
          rw [← ha_mod]; exact Nat.div_add_mod a.natAbs q
        have hdivZ : (q : ℤ) * ((a.natAbs / q : ℕ) : ℤ) + (z₁ : ℤ) = (a.natAbs : ℤ) := by
          exact_mod_cast hdiv
        rw [hdivZ, Int.natAbs_of_nonneg (by omega)]
      have hc_eq : (q : ℤ) * ((c.natAbs / q : ℕ) : ℤ) + (z₃ : ℤ) = c := by
        have hdiv : q * (c.natAbs / q) + z₃ = c.natAbs := by
          rw [← hc_mod]; exact Nat.div_add_mod c.natAbs q
        have hdivZ : (q : ℤ) * ((c.natAbs / q : ℕ) : ℤ) + (z₃ : ℤ) = (c.natAbs : ℤ) := by
          exact_mod_cast hdiv
        rw [hdivZ, Int.natAbs_of_nonneg (by omega)]
      refine ⟨((a.natAbs / q : ℕ) : ℤ), ((c.natAbs / q : ℕ) : ℤ), ?_, ha_eq, hc_eq⟩
      have hx : ((a.natAbs / q : ℕ) : ℝ) + u 0 = (a : ℝ) / (q : ℝ) := by
        have hR := congrArg (Int.cast : ℤ → ℝ) ha_eq
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast] at hR
        rw [hu0]; field_simp [hq0.ne']; linarith
      have hy : ((c.natAbs / q : ℕ) : ℝ) + u 1 = (c : ℝ) / (q : ℝ) := by
        have hR := congrArg (Int.cast : ℤ → ℝ) hc_eq
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast] at hR
        rw [hu1]; field_simp [hq0.ne']; linarith
      simp only [Int.cast_natCast, hx, hy]
      refine ⟨div_le_div_of_nonneg_right h1 hq0.le, div_le_div_of_nonneg_right h2 hq0.le, ?_,
        div_le_div_of_nonneg_right h4 hq0.le, ?_⟩
      · rw [div_mul_div_comm, ← sq]; exact div_lt_div_of_pos_right h3 (by positivity)
      · rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h5 hq0.le
  have hT₁_fin : T₁.Finite :=
    Set.Finite.of_finite_image (himg.symm ▸ finite_residueSlice q M R₁ z) hg_inj.injOn
  have hT₀_mem : ∀ p : ℤ × ℤ, p ∈ T₀ ↔
      1 ≤ (p.1 : ℝ) + u 0 ∧ 1 ≤ (p.2 : ℝ) + u 1 ∧
      ((p.1 : ℝ) + u 0) * ((p.2 : ℝ) + u 1) < M / (q : ℝ) ^ 2 ∧
      (p.2 : ℝ) + u 1 ≤ (p.1 : ℝ) + u 0 ∧
      (p.1 : ℝ) + u 0 ≤ R₁ * ((p.2 : ℝ) + u 1) := by
    intro p
    simp [T₀, mem_sRegion_iff]
  have hT₀_sub : T₀ ⊆ T₁ := by
    intro p hp
    rw [hT₀_mem] at hp
    have hinv : 1 / (q : ℝ) ≤ 1 := (div_le_one hq0).mpr hqR
    exact ⟨le_trans hinv hp.1, le_trans hinv hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  have hdiff_sub : T₁ \ T₀ ⊆
      ((Finset.Icc (0 : ℤ) (⌊R₁⌋₊ : ℤ)).image fun a' ↦ (a', (0 : ℤ)) : Set (ℤ × ℤ)) := by
    rintro ⟨a', c'⟩ ⟨hp₁, hp₀⟩
    simp only [T₁, Set.mem_ofPred_eq] at hp₁
    rw [hT₀_mem] at hp₀
    rcases hp₁ with ⟨h1, h2, h3, h4, h5⟩
    have hc_lt1 : (c' : ℝ) + u 1 < 1 := by
      by_contra hge
      push Not at hge
      exact hp₀ ⟨le_trans hge h4, hge, h3, h4, h5⟩
    have hc_ge0 : (0 : ℤ) ≤ c' := by
      have : (-1 : ℝ) < (c' : ℝ) := by linarith [div_pos zero_lt_one hq0]
      have : (-1 : ℤ) < c' := by exact_mod_cast this
      omega
    have hc_le0 : c' ≤ 0 := by
      have : (c' : ℝ) < 1 := by linarith
      have : c' < 1 := by exact_mod_cast this
      omega
    have hc0 : c' = 0 := by omega
    subst hc0
    have ha_ge0 : (0 : ℤ) ≤ a' := by
      have : (-1 : ℝ) < (a' : ℝ) := by linarith [div_pos zero_lt_one hq0]
      have : (-1 : ℤ) < a' := by exact_mod_cast this
      omega
    have ha_le : a' ≤ (⌊R₁⌋₊ : ℤ) := by
      have haR : (a' : ℝ) < R₁ := by nlinarith
      have ha_nat : a'.toNat ≤ ⌊R₁⌋₊ := Nat.le_floor (by
        have hcast : ((a'.toNat : ℕ) : ℝ) = (a' : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg ha_ge0
        linarith)
      have hcast : (a'.toNat : ℤ) = a' := Int.toNat_of_nonneg ha_ge0
      omega
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨a', ⟨ha_ge0, ha_le⟩, rfl⟩
  have hdiff_le : ((T₁ \ T₀).ncard : ℝ) ≤ R₁ + 1 := by
    have h1 : (T₁ \ T₀).ncard ≤
        ((Finset.Icc (0 : ℤ) (⌊R₁⌋₊ : ℤ)).image fun a' ↦ (a', (0 : ℤ))).card :=
      (Set.ncard_le_ncard hdiff_sub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    have h2 : ((Finset.Icc (0 : ℤ) (⌊R₁⌋₊ : ℤ)).image fun a' ↦ (a', (0 : ℤ))).card ≤
        ⌊R₁⌋₊ + 1 := by
      calc ((Finset.Icc (0 : ℤ) (⌊R₁⌋₊ : ℤ)).image fun a' ↦ (a', (0 : ℤ))).card
          ≤ (Finset.Icc (0 : ℤ) (⌊R₁⌋₊ : ℤ)).card := Finset.card_image_le
        _ = ⌊R₁⌋₊ + 1 := by rw [Int.card_Icc]; omega
    have h3 : ((T₁ \ T₀).ncard : ℝ) ≤ (⌊R₁⌋₊ : ℝ) + 1 := by exact_mod_cast h1.trans h2
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ R₁)]
  have hncard_slice : (residueSlice q M R₁ z).ncard = T₁.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ hg_inj]
  have hncard_T₁ : T₁.ncard = T₀.ncard + (T₁ \ T₀).ncard := by
    have hunion : T₁ = T₀ ∪ (T₁ \ T₀) := (Set.union_sdiff_cancel hT₀_sub).symm
    have hdisj : Disjoint T₀ (T₁ \ T₀) := disjoint_sdiff_self_right
    nth_rw 1 [hunion]
    exact Set.ncard_union_eq hdisj (hT₁_fin.subset hT₀_sub) hT₁_fin.sdiff
  have hshift : |((T₀.ncard : ℝ)) - (M / (q : ℝ) ^ 2 / 2) * Real.log R₁| ≤
      64 * (R₁ * Real.sqrt (M / (q : ℝ) ^ 2) + R₁ * Real.log R₁ + R₁) :=
    abs_sLattice_shifted_ncard_sub_le (div_nonneg hM (sq_nonneg (q : ℝ))) hR₁ u
  have hsqrt_le : Real.sqrt (M / (q : ℝ) ^ 2) ≤ Real.sqrt M :=
    Real.sqrt_le_sqrt (div_le_self hM (by nlinarith))
  have hcast_eq : ((residueSlice q M R₁ z).ncard : ℝ) - (M / (q : ℝ) ^ 2 / 2) * Real.log R₁ =
      ((T₀.ncard : ℝ) - (M / (q : ℝ) ^ 2 / 2) * Real.log R₁) + ((T₁ \ T₀).ncard : ℝ) := by
    rw [hncard_slice, hncard_T₁, Nat.cast_add]; ring
  rw [hcast_eq]
  have htri := abs_add_le ((T₀.ncard : ℝ) - (M / (q : ℝ) ^ 2 / 2) * Real.log R₁)
    ((T₁ \ T₀).ncard : ℝ)
  have habs_diff : |((T₁ \ T₀).ncard : ℝ)| = ((T₁ \ T₀).ncard : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [habs_diff] at htri
  have hlogR₁ : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
  nlinarith [Real.sqrt_nonneg M]

/-- Proposition 4.8 (`Apr_14.tex`), explicit universal error bound valid for all `τ : ZMod 32`,
odd squarefree `n` divisible by all odd primes `≤ R₂`, and `N ≥ 1`. -/
theorem abs_nCarefreeTripleSet_ncard_sub_le {n : ℕ} (hn_odd : Odd n) (hn_sq : Squarefree n)
    (τ : ZMod 32) {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hdiv : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℝ) ≤ R₂ → ℓ ∣ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      |((nCarefreeTripleSet n τ N R₁ R₂).ncard : ℝ) -
        (N / (2 * 1024)) * Real.log R₁ *
          (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
          (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)| ≤
        C * Real.sqrt N := by
  have hn0 : n ≠ 0 := hn_sq.ne_zero
  let q : ℕ := 32 * n ^ 2
  have hq : 0 < q := mul_pos (by decide) (pow_pos (Nat.pos_of_ne_zero hn0) 2)
  have : NeZero q := ⟨hq.ne'⟩
  have hlogR₁ : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
  refine ⟨R₂ * (q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)), by positivity, fun N hN ↦ ?_⟩
  have hsqrtN : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  rw [nCarefreeTripleSet_ncard_eq_sum hn0 τ N R₁ R₂, Nat.cast_sum]
  have hmain_rew :
      (N / (2 * 1024)) * Real.log R₁ *
        (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
        (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) =
      ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, ∑ _z ∈ omegaFiber n τ b,
        (N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Icc] at hb
    have hb_pos : 0 < b := by omega
    have hbR : (b : ℝ) ≤ R₂ := le_trans (by exact_mod_cast hb.2) (Nat.floor_le (by linarith))
    have hbn : ∀ ℓ ∈ b.primeFactors, ℓ ≠ 2 → ℓ ∣ n := by
      intro ℓ hℓ hℓ2
      have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
      have hℓb : ℓ ≤ b := Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hℓ)
      exact hdiv ℓ hℓp hℓ2 (le_trans (by exact_mod_cast hℓb) hbR)
    have hfib := card_omegaFiber_div_eq hn_odd hn_sq τ hb_pos hbn
    rw [Finset.sum_const, nsmul_eq_mul]
    have hq_cast : (q : ℝ) = 32 * (n : ℝ) ^ 2 := by simp [q]
    have hb_pow : ((b : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (b : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity)]
    calc (N / (2 * 1024)) * Real.log R₁ *
            (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
            ((nCarefreeCountPerB τ b : ℝ) * alphaTrue b)
        = (N / 2) * Real.log R₁ * (((nCarefreeCountPerB τ b : ℝ) / 1024) *
            (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) * alphaTrue b) := by
          ring
      _ = (N / 2) * Real.log R₁ * (((omegaFiber n τ b).card : ℝ) / ((32 * (n : ℝ) ^ 2) ^ 2) *
            (b : ℝ) ^ (-(2 : ℝ) / 3)) := by rw [← hfib]
      _ = ((omegaFiber n τ b).card : ℝ) *
            ((N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁) := by
          rw [hq_cast, ← hb_pow, div_eq_mul_inv N ((b : ℝ) ^ ((2 : ℝ) / 3))]; ring
  rw [hmain_rew, ← Finset.sum_sub_distrib]
  have hper_b : ∀ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
      |((∑ z ∈ omegaFiber n τ b,
          (residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z).ncard : ℕ) : ℝ) -
        ∑ _z ∈ omegaFiber n τ b,
          (N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁| ≤
      (q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)) * Real.sqrt N := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
    have hbp : (1 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hb1 (by norm_num)
    have hM_nn : 0 ≤ N / (b : ℝ) ^ ((2 : ℝ) / 3) := div_nonneg (by linarith) (by linarith)
    have hsqrt_le : Real.sqrt (N / (b : ℝ) ^ ((2 : ℝ) / 3)) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (div_le_self (by linarith) hbp)
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc |∑ z ∈ omegaFiber n τ b,
            (((residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z).ncard : ℝ) -
              (N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁)|
        ≤ ∑ z ∈ omegaFiber n τ b,
            |((residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z).ncard : ℝ) -
              (N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ omegaFiber n τ b, 66 * (R₁ * Real.log R₁ + 2 * R₁) * Real.sqrt N := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hbd := abs_residueSlice_ncard_sub_le hq hM_nn hR₁ z
          have h1 : R₁ * Real.sqrt (N / (b : ℝ) ^ ((2 : ℝ) / 3)) ≤ R₁ * Real.sqrt N := by
            nlinarith
          have h2 : R₁ * Real.log R₁ + R₁ ≤ (R₁ * Real.log R₁ + R₁) * Real.sqrt N := by
            have : 0 ≤ R₁ * Real.log R₁ + R₁ := by positivity
            nlinarith
          linarith
      _ = ((omegaFiber n τ b).card : ℝ) * (66 * (R₁ * Real.log R₁ + 2 * R₁) * Real.sqrt N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁) * Real.sqrt N) := by
          have hcard : ((omegaFiber n τ b).card : ℝ) ≤ (q : ℝ) ^ 2 := by
            have hle : (omegaFiber n τ b).card ≤ Fintype.card (ZMod q × ZMod q) :=
              Finset.card_le_univ _
            rw [Fintype.card_prod, ZMod.card, ← sq] at hle
            exact_mod_cast hle
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)) * Real.sqrt N := by ring
  calc |∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
          ((((∑ z ∈ omegaFiber n τ b,
              (residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z).ncard : ℕ) : ℝ) -
            ∑ _z ∈ omegaFiber n τ b,
              (N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁))|
      ≤ ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
          |((∑ z ∈ omegaFiber n τ b,
              (residueSlice q (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ z).ncard : ℕ) : ℝ) -
            ∑ _z ∈ omegaFiber n τ b,
              (N / (b : ℝ) ^ ((2 : ℝ) / 3) / (q : ℝ) ^ 2 / 2) * Real.log R₁| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Finset.Icc 1 ⌊R₂⌋₊,
          (q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)) * Real.sqrt N :=
        Finset.sum_le_sum hper_b
    _ = ((Finset.Icc 1 ⌊R₂⌋₊).card : ℝ) *
          ((q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)) * Real.sqrt N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ R₂ * ((q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)) * Real.sqrt N) := by
        have hcard : ((Finset.Icc 1 ⌊R₂⌋₊).card : ℝ) ≤ R₂ := by
          rw [Nat.card_Icc, show ⌊R₂⌋₊ + 1 - 1 = ⌊R₂⌋₊ by omega]
          exact Nat.floor_le (by linarith)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = R₂ * (q : ℝ) ^ 2 * (66 * (R₁ * Real.log R₁ + 2 * R₁)) * Real.sqrt N := by ring

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨max 0 b ^ 2, fun x hx ↦
      le_trans (le_max_right 0 b)
        (by rw [← Real.sqrt_sq (le_max_left 0 b)]; exact Real.sqrt_le_sqrt hx)⟩

/-- Proposition 4.8 (`Apr_14.tex`), limit form as `N → ∞`. -/
theorem tendsto_nCarefreeTripleSet_div {n : ℕ} (hn_odd : Odd n) (hn_sq : Squarefree n)
    (τ : ZMod 32) {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hdiv : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℝ) ≤ R₂ → ℓ ∣ n) :
    Tendsto
      (fun N : ℝ ↦ ((nCarefreeTripleSet n τ N R₁ R₂).ncard : ℝ) / N)
      atTop
      (nhds ((1 / (2 * 1024)) * Real.log R₁ *
        (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
        (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b))) := by
  obtain ⟨C, hC, hbd⟩ := abs_nCarefreeTripleSet_ncard_sub_le hn_odd hn_sq τ hR₁ hR₂ hdiv
  set L : ℝ := (1 / (2 * 1024)) * Real.log R₁ *
    (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
    (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun N : ℝ ↦ C / Real.sqrt N) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  have hNpos : 0 < N := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [Real.norm_eq_abs]
  have hrew : ((nCarefreeTripleSet n τ N R₁ R₂).ncard : ℝ) / N - L =
      (((nCarefreeTripleSet n τ N R₁ R₂).ncard : ℝ) -
        (N / (2 * 1024)) * Real.log R₁ *
          (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
          (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) / N := by
    simp only [L]; field_simp [hNpos.ne']
  rw [hrew, abs_div, abs_of_pos hNpos]
  calc |((nCarefreeTripleSet n τ N R₁ R₂).ncard : ℝ) -
          (N / (2 * 1024)) * Real.log R₁ *
            (∏ ℓ ∈ n.primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
            (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)| / N
      ≤ (C * Real.sqrt N) / N := div_le_div_of_nonneg_right (hbd N hN) hNpos.le
    _ = C / Real.sqrt N := by
        rw [div_eq_div_iff hNpos.ne' hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hNpos.le]

/-! ### Section 3: Lemma 4.9 (uniform upper bound and cutoff for `primeBadTripleSet`) -/

private def divSlice (d₁ d₂ d₃ : ℕ) (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  { t ∈ rLattice N R₁ R₂ | d₁ ∣ t.1.natAbs ∧ d₂ ∣ t.2.1.natAbs ∧ d₃ ∣ t.2.2.natAbs }

private lemma finite_divSlice (d₁ d₂ d₃ : ℕ) (N R₁ R₂ : ℝ) :
    (divSlice d₁ d₂ d₃ N R₁ R₂).Finite :=
  (finite_rLattice N R₁ R₂).subset fun _ ht ↦ ht.1

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hEq : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x := by ext y; simp
    rw [hEq]
    exact (Set.ncard_union_le (f a) (⋃ x ∈ t, f x)).trans
      (Nat.add_le_add_left (ih fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)) _)

private lemma card_divSlice_le {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    {N R₁ R₂ : ℝ} (hN : 0 ≤ N) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ((divSlice d₁ d₂ d₃ N R₁ R₂).ncard : ℝ) ≤
      R₂ * ((3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) *
        (N / ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ))) + Real.sqrt (R₁ * N)) := by
  have hd₁R : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₂R : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
  have hd₃R : (1 : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast hd₃
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by linarith
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by linarith
  have hd₃_pos : (0 : ℝ) < (d₃ : ℝ) := by linarith
  have hd₂p : (1 : ℝ) ≤ (d₂ : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hd₂R (by norm_num)
  let M : ℝ := N / ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ))
  let R₀_eff : ℝ := (d₃ : ℝ) / (d₁ : ℝ)
  let R₁_eff : ℝ := ((d₃ : ℝ) / (d₁ : ℝ)) * R₁
  let g : ℕ → ℤ × ℤ → ℤ × ℤ × ℤ :=
    fun b' p ↦ ((d₁ : ℤ) * p.1, (d₂ : ℤ) * (b' : ℤ), (d₃ : ℤ) * p.2)
  have hsub : divSlice d₁ d₂ d₃ N R₁ R₂ ⊆
      ⋃ b' ∈ Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊, g b' '' sGenLattice M R₀_eff R₁_eff := by
    rintro ⟨a, b, c⟩ ⟨hlat, hda, hdb, hdc⟩
    rw [mem_rLattice_iff] at hlat
    rcases hlat with ⟨ha1, hb1, hc1, hprod, hca, haR, hbR⟩
    have ha_pos : (1 : ℤ) ≤ a := by exact_mod_cast ha1
    have hb_pos : (1 : ℤ) ≤ b := by exact_mod_cast hb1
    have hc_pos : (1 : ℤ) ≤ c := by exact_mod_cast hc1
    obtain ⟨a', ha'⟩ := hda
    obtain ⟨b', hb'⟩ := hdb
    obtain ⟨c', hc'⟩ := hdc
    have ha'_pos : 1 ≤ a' := by
      have : 0 < a.natAbs := by omega
      rcases Nat.eq_zero_or_pos a' with rfl | h; · simp at ha'; omega
      · exact h
    have hb'_pos : 1 ≤ b' := by
      have : 0 < b.natAbs := by omega
      rcases Nat.eq_zero_or_pos b' with rfl | h; · simp at hb'; omega
      · exact h
    have hc'_pos : 1 ≤ c' := by
      have : 0 < c.natAbs := by omega
      rcases Nat.eq_zero_or_pos c' with rfl | h; · simp at hc'; omega
      · exact h
    have ha_eq : (d₁ : ℤ) * (a' : ℤ) = a := by
      have : (d₁ : ℤ) * (a' : ℤ) = (a.natAbs : ℤ) := by exact_mod_cast ha'.symm
      rw [this, Int.natAbs_of_nonneg (by omega)]
    have hb_eq : (d₂ : ℤ) * (b' : ℤ) = b := by
      have : (d₂ : ℤ) * (b' : ℤ) = (b.natAbs : ℤ) := by exact_mod_cast hb'.symm
      rw [this, Int.natAbs_of_nonneg (by omega)]
    have hc_eq : (d₃ : ℤ) * (c' : ℤ) = c := by
      have : (d₃ : ℤ) * (c' : ℤ) = (c.natAbs : ℤ) := by exact_mod_cast hc'.symm
      rw [this, Int.natAbs_of_nonneg (by omega)]
    have haR_eq : (a : ℝ) = (d₁ : ℝ) * (a' : ℝ) := by exact_mod_cast ha_eq.symm
    have hbR_eq : (b : ℝ) = (d₂ : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq.symm
    have hcR_eq : (c : ℝ) = (d₃ : ℝ) * (c' : ℝ) := by exact_mod_cast hc_eq.symm
    rw [Set.mem_iUnion]
    refine ⟨b', ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨Finset.mem_Icc.mpr ⟨hb'_pos, Nat.le_floor ((le_div_iff₀ hd₂_pos).mpr (by linarith))⟩,
      ((a' : ℤ), (c' : ℤ)), ?_, Prod.ext ha_eq (Prod.ext hb_eq hc_eq)⟩
    rw [mem_sGenLattice_iff]
    dsimp only
    have hc'_posR : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'_pos
    have hb'1R : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'_pos
    have hb'p : (1 : ℝ) ≤ (b' : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hb'1R (by norm_num)
    refine ⟨by exact_mod_cast ha'_pos, by exact_mod_cast hc'_pos, ?_, ?_, ?_⟩
    · simp only [Int.cast_natCast, M]
      rw [lt_div_iff₀ (by positivity)]
      rw [haR_eq, hbR_eq, hcR_eq, Real.mul_rpow hd₂_pos.le (by positivity)] at hprod
      have hle : (a' : ℝ) * (c' : ℝ) * ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ)) ≤
          (d₁ : ℝ) * (a' : ℝ) * ((d₂ : ℝ) ^ ((2 : ℝ) / 3) * (b' : ℝ) ^ ((2 : ℝ) / 3)) *
            ((d₃ : ℝ) * (c' : ℝ)) := by
        have hnn :
            0 ≤ (d₁ : ℝ) * (a' : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * ((d₃ : ℝ) * (c' : ℝ)) := by
          positivity
        nlinarith
      linarith
    · simp only [Int.cast_natCast, R₀_eff]
      rw [div_le_div_iff₀ hd₁_pos hc'_posR]
      rw [haR_eq, hcR_eq] at hca; linarith
    · simp only [Int.cast_natCast, R₁_eff]
      rw [div_le_iff₀ hc'_posR, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hd₁_pos]
      rw [haR_eq, hcR_eq] at haR; linarith
  have hfin_u : (⋃ b' ∈ Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊,
      g b' '' sGenLattice M R₀_eff R₁_eff).Finite :=
    (Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊).finite_toSet.biUnion fun _ _ ↦
      (finite_sGenLattice M R₀_eff R₁_eff).image _
  have hcard1 : ((divSlice d₁ d₂ d₃ N R₁ R₂).ncard : ℝ) ≤
      ∑ b' ∈ Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊,
        ((g b' '' sGenLattice M R₀_eff R₁_eff).ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub hfin_u
    have h2 := ncard_biUnion_finset_le (Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊)
      (fun b' ↦ g b' '' sGenLattice M R₀_eff R₁_eff)
      (fun _ _ ↦ (finite_sGenLattice M R₀_eff R₁_eff).image _)
    exact_mod_cast h1.trans h2
  have hR₀_pos : 0 < R₀_eff := div_pos hd₃_pos hd₁_pos
  have hR_le : R₀_eff ≤ R₁_eff := by
    simp only [R₀_eff, R₁_eff]; nlinarith
  have hM_nn : 0 ≤ M := div_nonneg hN (by positivity)
  have hratio : R₁_eff / R₀_eff = R₁ := by
    simp only [R₀_eff, R₁_eff]; field_simp [hd₁_pos.ne', hd₃_pos.ne']
  have hprod_le : R₁_eff * M ≤ R₁ * N := by
    have hd₂p_ne : (d₂ : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
    have heq : R₁_eff * M = (R₁ * N) / ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ ((2 : ℝ) / 3)) := by
      simp only [R₁_eff, M]; field_simp [hd₁_pos.ne', hd₃_pos.ne', hd₂p_ne]
    rw [heq]
    exact div_le_self (by positivity) (by nlinarith)
  have hgen := card_sGenLattice_le hM_nn hR₀_pos hR_le
  rw [hratio] at hgen
  have hsqrt_le : Real.sqrt (R₁_eff * M) ≤ Real.sqrt (R₁ * N) := Real.sqrt_le_sqrt hprod_le
  have hper : ∀ b' ∈ Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊,
      ((g b' '' sGenLattice M R₀_eff R₁_eff).ncard : ℝ) ≤
        (3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) * M + Real.sqrt (R₁ * N) := by
    intro b' _
    have hle : ((g b' '' sGenLattice M R₀_eff R₁_eff).ncard : ℝ) ≤
        ((sGenLattice M R₀_eff R₁_eff).ncard : ℝ) := by
      exact_mod_cast Set.ncard_image_le (finite_sGenLattice M R₀_eff R₁_eff)
    linarith
  have hcard_Icc : ((Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊).card : ℝ) ≤ R₂ := by
    rw [Nat.card_Icc, show ⌊R₂ / (d₂ : ℝ)⌋₊ + 1 - 1 = ⌊R₂ / (d₂ : ℝ)⌋₊ by omega]
    exact (Nat.floor_le (div_nonneg (by linarith) hd₂_pos.le)).trans
      (div_le_self (by linarith) hd₂R)
  have hnn : 0 ≤ (3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) * M + Real.sqrt (R₁ * N) := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
    positivity
  calc ((divSlice d₁ d₂ d₃ N R₁ R₂).ncard : ℝ)
      ≤ ∑ b' ∈ Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊,
          ((g b' '' sGenLattice M R₀_eff R₁_eff).ncard : ℝ) := hcard1
    _ ≤ ∑ _b' ∈ Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊,
          ((3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) * M + Real.sqrt (R₁ * N)) :=
        Finset.sum_le_sum hper
    _ = ((Finset.Icc 1 ⌊R₂ / (d₂ : ℝ)⌋₊).card : ℝ) *
          ((3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) * M + Real.sqrt (R₁ * N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ R₂ * ((3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) * M + Real.sqrt (R₁ * N)) :=
        mul_le_mul_of_nonneg_right hcard_Icc hnn

private lemma prime_sq_dvd_mul_cases {ℓ x y : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ^ 2 ∣ x * y) :
    ℓ ^ 2 ∣ x ∨ ℓ ^ 2 ∣ y ∨ (ℓ ∣ x ∧ ℓ ∣ y) := by
  by_cases hx : ℓ ∣ x
  · by_cases hy : ℓ ∣ y
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact Or.inl (((hℓ.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right hd)
  · exact Or.inr (Or.inl (((hℓ.coprime_iff_not_dvd.mpr hx).pow_left 2).dvd_of_dvd_mul_left hd))

/-- Lemma 4.9 (`Apr_14.tex`): uniform upper bound `O_{R₁, R₂}(N / ℓ^(4/3) + √N)` for the number
of non-`ℓ`-carefree triples in `R_{ℤ³}(N, R₁, R₂)`, with constant independent of `ℓ` and `N`. -/
theorem card_primeBadTripleSet_le {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℕ), ℓ.Prime → ∀ (N : ℝ), 0 ≤ N →
      ((primeBadTripleSet ℓ N R₁ R₂).ncard : ℝ) ≤
        C * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3) + Real.sqrt N) := by
  let K : ℝ := 3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁ + Real.sqrt R₁
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogR₁ : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
  have hK : 0 ≤ K := by positivity
  refine ⟨6 * R₂ * K, by positivity, fun ℓ hℓ N hN ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := hℓ.one_le
  have hℓ2 : 1 ≤ ℓ ^ 2 := by nlinarith
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hsub : primeBadTripleSet ℓ N R₁ R₂ ⊆
      divSlice (ℓ ^ 2) 1 1 N R₁ R₂ ∪ divSlice 1 (ℓ ^ 2) 1 N R₁ R₂ ∪
      divSlice 1 1 (ℓ ^ 2) N R₁ R₂ ∪ divSlice ℓ ℓ 1 N R₁ R₂ ∪
      divSlice ℓ 1 ℓ N R₁ R₂ ∪ divSlice 1 ℓ ℓ N R₁ R₂ := by
    intro t ⟨hlat, hbad⟩
    rw [isPrimeCarefree_iff] at hbad
    push Not at hbad
    have hor : ℓ ^ 2 ∣ t.1.natAbs * t.2.1.natAbs ∨
        ℓ ^ 2 ∣ t.2.1.natAbs * t.2.2.natAbs ∨
        ℓ ^ 2 ∣ t.2.2.natAbs * t.1.natAbs := by tauto
    rcases hor with hab | hbc | hca
    · rcases prime_sq_dvd_mul_cases hℓ hab with h1 | h2 | ⟨ha, hb⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hlat, h1, one_dvd _, one_dvd _⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hlat, one_dvd _, h2, one_dvd _⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨hlat, ha, hb, one_dvd _⟩))
    · rcases prime_sq_dvd_mul_cases hℓ hbc with h2 | h3 | ⟨hb, hc⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hlat, one_dvd _, h2, one_dvd _⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hlat, one_dvd _, one_dvd _, h3⟩)))
      · exact Or.inr ⟨hlat, one_dvd _, hb, hc⟩
    · rcases prime_sq_dvd_mul_cases hℓ hca with h3 | h1 | ⟨hc, ha⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hlat, one_dvd _, one_dvd _, h3⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hlat, h1, one_dvd _, one_dvd _⟩))))
      · exact Or.inl (Or.inr ⟨hlat, ha, one_dvd _, hc⟩)
  have hfin_u : (divSlice (ℓ ^ 2) 1 1 N R₁ R₂ ∪ divSlice 1 (ℓ ^ 2) 1 N R₁ R₂ ∪
      divSlice 1 1 (ℓ ^ 2) N R₁ R₂ ∪ divSlice ℓ ℓ 1 N R₁ R₂ ∪
      divSlice ℓ 1 ℓ N R₁ R₂ ∪ divSlice 1 ℓ ℓ N R₁ R₂).Finite :=
    (((((finite_divSlice _ _ _ _ _ _).union (finite_divSlice _ _ _ _ _ _)).union
      (finite_divSlice _ _ _ _ _ _)).union (finite_divSlice _ _ _ _ _ _)).union
      (finite_divSlice _ _ _ _ _ _)).union (finite_divSlice _ _ _ _ _ _)
  have hsum6 : ((primeBadTripleSet ℓ N R₁ R₂).ncard : ℝ) ≤
      ((divSlice (ℓ ^ 2) 1 1 N R₁ R₂).ncard : ℝ) +
      ((divSlice 1 (ℓ ^ 2) 1 N R₁ R₂).ncard : ℝ) +
      ((divSlice 1 1 (ℓ ^ 2) N R₁ R₂).ncard : ℝ) +
      ((divSlice ℓ ℓ 1 N R₁ R₂).ncard : ℝ) +
      ((divSlice ℓ 1 ℓ N R₁ R₂).ncard : ℝ) +
      ((divSlice 1 ℓ ℓ N R₁ R₂).ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub hfin_u
    have h2 := Set.ncard_union_le
      (divSlice (ℓ ^ 2) 1 1 N R₁ R₂ ∪ divSlice 1 (ℓ ^ 2) 1 N R₁ R₂ ∪
        divSlice 1 1 (ℓ ^ 2) N R₁ R₂ ∪ divSlice ℓ ℓ 1 N R₁ R₂ ∪ divSlice ℓ 1 ℓ N R₁ R₂)
      (divSlice 1 ℓ ℓ N R₁ R₂)
    have h3 := Set.ncard_union_le
      (divSlice (ℓ ^ 2) 1 1 N R₁ R₂ ∪ divSlice 1 (ℓ ^ 2) 1 N R₁ R₂ ∪
        divSlice 1 1 (ℓ ^ 2) N R₁ R₂ ∪ divSlice ℓ ℓ 1 N R₁ R₂)
      (divSlice ℓ 1 ℓ N R₁ R₂)
    have h4 := Set.ncard_union_le
      (divSlice (ℓ ^ 2) 1 1 N R₁ R₂ ∪ divSlice 1 (ℓ ^ 2) 1 N R₁ R₂ ∪
        divSlice 1 1 (ℓ ^ 2) N R₁ R₂)
      (divSlice ℓ ℓ 1 N R₁ R₂)
    have h5 := Set.ncard_union_le
      (divSlice (ℓ ^ 2) 1 1 N R₁ R₂ ∪ divSlice 1 (ℓ ^ 2) 1 N R₁ R₂)
      (divSlice 1 1 (ℓ ^ 2) N R₁ R₂)
    have h6 := Set.ncard_union_le
      (divSlice (ℓ ^ 2) 1 1 N R₁ R₂) (divSlice 1 (ℓ ^ 2) 1 N R₁ R₂)
    have hnat : (primeBadTripleSet ℓ N R₁ R₂).ncard ≤
        (divSlice (ℓ ^ 2) 1 1 N R₁ R₂).ncard + (divSlice 1 (ℓ ^ 2) 1 N R₁ R₂).ncard +
        (divSlice 1 1 (ℓ ^ 2) N R₁ R₂).ncard + (divSlice ℓ ℓ 1 N R₁ R₂).ncard +
        (divSlice ℓ 1 ℓ N R₁ R₂).ncard + (divSlice 1 ℓ ℓ N R₁ R₂).ncard := by omega
    exact_mod_cast hnat
  have hbound_piece : ∀ d₁ d₂ d₃ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ d₃ →
      (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤ (d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ) →
      ((divSlice d₁ d₂ d₃ N R₁ R₂).ncard : ℝ) ≤
        R₂ * K * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3) + Real.sqrt N) := by
    intro d₁ d₂ d₃ hd₁ hd₂ hd₃ hdenom
    have h1 := card_divSlice_le hd₁ hd₂ hd₃ hN hR₁ hR₂
    have hdiv_le : N / ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ)) ≤
        N / (ℓ : ℝ) ^ ((4 : ℝ) / 3) :=
      div_le_div_of_nonneg_left hN (Real.rpow_pos_of_pos hℓ0 _) hdenom
    have hsqrt_eq : Real.sqrt (R₁ * N) = Real.sqrt R₁ * Real.sqrt N :=
      Real.sqrt_mul (by linarith) N
    have hK1 : 3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁ ≤ K := by
      simp only [K]; linarith [Real.sqrt_nonneg R₁]
    have hK2 : Real.sqrt R₁ ≤ K := by
      simp only [K]; linarith
    have hstep1 : (3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) *
          (N / ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ))) ≤
        K * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3)) := by
      calc (3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) *
              (N / ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ)))
          ≤ (3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by linarith)
        _ ≤ K * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hK1 (div_nonneg hN (Real.rpow_nonneg hℓ0.le _))
    have hstep2 : Real.sqrt (R₁ * N) ≤ K * Real.sqrt N := by
      rw [hsqrt_eq]; exact mul_le_mul_of_nonneg_right hK2 (Real.sqrt_nonneg N)
    calc ((divSlice d₁ d₂ d₃ N R₁ R₂).ncard : ℝ)
        ≤ R₂ * ((3 / 2 + Real.log 2 + (1 / 2) * Real.log R₁) *
            (N / ((d₁ : ℝ) * (d₂ : ℝ) ^ ((2 : ℝ) / 3) * (d₃ : ℝ))) + Real.sqrt (R₁ * N)) := h1
      _ ≤ R₂ * (K * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3)) + K * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (add_le_add hstep1 hstep2) (by linarith)
      _ = R₂ * K * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3) + Real.sqrt N) := by ring
  have hp1 :
      (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤ ((ℓ ^ 2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℕ) := by
    simp only [Nat.cast_pow, Nat.cast_one, Real.one_rpow, mul_one]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓR (by norm_num)
  have hp2 :
      (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤ ((1 : ℕ) : ℝ) * ((ℓ ^ 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℕ) := by
    simp only [Nat.cast_pow, Nat.cast_one, one_mul, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    exact le_of_eq (by congr 1; norm_num)
  have hp3 :
      (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤
        ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((ℓ ^ 2 : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_one, Real.one_rpow, one_mul]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓR (by norm_num)
  have hp4 : (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤ (ℓ : ℝ) * (ℓ : ℝ) ^ ((2 : ℝ) / 3) * ((1 : ℕ) : ℝ) := by
    simp only [Nat.cast_one, mul_one]
    rw [← Real.rpow_one_add' hℓ0.le (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le hℓR (by norm_num)
  have hp5 : (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤ (ℓ : ℝ) * ((1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (ℓ : ℝ) := by
    simp only [Nat.cast_one, Real.one_rpow, mul_one, ← sq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hℓR (by norm_num)
  have hp6 : (ℓ : ℝ) ^ ((4 : ℝ) / 3) ≤ ((1 : ℕ) : ℝ) * (ℓ : ℝ) ^ ((2 : ℝ) / 3) * (ℓ : ℝ) := by
    simp only [Nat.cast_one, one_mul, mul_comm ((ℓ : ℝ) ^ ((2 : ℝ) / 3))]
    rw [← Real.rpow_one_add' hℓ0.le (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le hℓR (by norm_num)
  have hb1 := hbound_piece (ℓ ^ 2) 1 1 hℓ2 le_rfl le_rfl hp1
  have hb2 := hbound_piece 1 (ℓ ^ 2) 1 le_rfl hℓ2 le_rfl hp2
  have hb3 := hbound_piece 1 1 (ℓ ^ 2) le_rfl le_rfl hℓ2 hp3
  have hb4 := hbound_piece ℓ ℓ 1 hℓ1 hℓ1 le_rfl hp4
  have hb5 := hbound_piece ℓ 1 ℓ hℓ1 le_rfl hℓ1 hp5
  have hb6 := hbound_piece 1 ℓ ℓ le_rfl hℓ1 hℓ1 hp6
  linarith

/-- Vanishing cutoff for `primeBadTripleSet`: if `ℓ` is prime with `R₂ < ℓ` and `√N < ℓ`,
then `primeBadTripleSet ℓ N R₁ R₂ = ∅`. -/
theorem primeBadTripleSet_eq_empty_of_gt {ℓ : ℕ} (hℓ : ℓ.Prime) {N R₁ R₂ : ℝ} (hN : 0 ≤ N)
    (hℓR₂ : R₂ < (ℓ : ℝ)) (hℓN : Real.sqrt N < (ℓ : ℝ)) :
    primeBadTripleSet ℓ N R₁ R₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, b, c⟩ ⟨hlat, hbad⟩
  rw [mem_rLattice_iff] at hlat
  rcases hlat with ⟨ha1, hb1, hc1, hprod, _, _, hbR⟩
  have ha_posZ : (1 : ℤ) ≤ a := by exact_mod_cast ha1
  have hb_posZ : (1 : ℤ) ≤ b := by exact_mod_cast hb1
  have hc_posZ : (1 : ℤ) ≤ c := by exact_mod_cast hc1
  have ha_pos : 0 < a.natAbs := by omega
  have hb_pos : 0 < b.natAbs := by omega
  have hc_pos : 0 < c.natAbs := by omega
  have haR : (a.natAbs : ℝ) = (a : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  have hbR_eq : (b.natAbs : ℝ) = (b : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  have hcR : (c.natAbs : ℝ) = (c : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  have hb_ndvd : ¬ ℓ ∣ b.natAbs := by
    intro hd
    have hle : (ℓ : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd hb_pos hd
    linarith
  have hbp : (1 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hb1 (by norm_num)
  have hac_lt : (a : ℝ) * (c : ℝ) < N := by nlinarith
  have hℓsq_gt : N < (ℓ : ℝ) ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg N) hℓN
    rwa [Real.mul_self_sqrt hN, ← sq] at hsq
  have hℓsq_le : (ℓ : ℝ) ^ 2 ≤ (a : ℝ) * (c : ℝ) := by
    rw [isPrimeCarefree_iff] at hbad
    push Not at hbad
    have hor : ℓ ^ 2 ∣ a.natAbs * b.natAbs ∨
        ℓ ^ 2 ∣ b.natAbs * c.natAbs ∨
        ℓ ^ 2 ∣ c.natAbs * a.natAbs := by tauto
    rcases hor with hab | hbc | hca
    · rcases prime_sq_dvd_mul_cases hℓ hab with ha2 | hb2 | ⟨_, hb⟩
      · have hle : (ℓ : ℝ) ^ 2 ≤ (a : ℝ) := by
          rw [← haR]; exact_mod_cast Nat.le_of_dvd ha_pos ha2
        nlinarith
      · exact absurd (dvd_trans (dvd_pow_self ℓ two_ne_zero) hb2) hb_ndvd
      · exact absurd hb hb_ndvd
    · rcases prime_sq_dvd_mul_cases hℓ hbc with hb2 | hc2 | ⟨hb, _⟩
      · exact absurd (dvd_trans (dvd_pow_self ℓ two_ne_zero) hb2) hb_ndvd
      · have hle : (ℓ : ℝ) ^ 2 ≤ (c : ℝ) := by
          rw [← hcR]; exact_mod_cast Nat.le_of_dvd hc_pos hc2
        nlinarith
      · exact absurd hb hb_ndvd
    · rcases prime_sq_dvd_mul_cases hℓ hca with hc2 | ha2 | ⟨hc, ha⟩
      · have hle : (ℓ : ℝ) ^ 2 ≤ (c : ℝ) := by
          rw [← hcR]; exact_mod_cast Nat.le_of_dvd hc_pos hc2
        nlinarith
      · have hle : (ℓ : ℝ) ^ 2 ≤ (a : ℝ) := by
          rw [← haR]; exact_mod_cast Nat.le_of_dvd ha_pos ha2
        nlinarith
      · have hlea : (ℓ : ℝ) ≤ (a : ℝ) := by
          rw [← haR]; exact_mod_cast Nat.le_of_dvd ha_pos ha
        have hlec : (ℓ : ℝ) ≤ (c : ℝ) := by
          rw [← hcR]; exact_mod_cast Nat.le_of_dvd hc_pos hc
        nlinarith
  linarith

/-! ### Section 4: Lemma 4.10 (tail sieve bound via Chebyshev) -/

private lemma summable_tailPrimeRpow (Y : ℝ) :
    Summable (fun ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) } ↦
      ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) := by
  have hall : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  exact hall.comp_injective Subtype.val_injective

/-- Lemma 4.10 (`Apr_14.tex`), explicit prime-counting form: uniform bound for `tailBadUnion`
over all `Y : ℝ` and `N ≥ R₂ ^ 2`. -/
theorem card_tailBadUnion_le {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y N : ℝ), R₂ ^ 2 ≤ N →
      ((tailBadUnion Y N R₁ R₂).ncard : ℝ) / N ≤
        C * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) +
        C * ((Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) / Real.sqrt N) := by
  obtain ⟨C, hC, hprime⟩ := card_primeBadTripleSet_le hR₁ hR₂
  refine ⟨C, hC, fun Y N hN ↦ ?_⟩
  have hR₂_sq : 1 ≤ R₂ ^ 2 := by nlinarith
  have hNpos : 0 < N := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hR₂_le_sqrt : R₂ ≤ Real.sqrt N := (Real.le_sqrt (by linarith) hNpos.le).mpr hN
  let S : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt N⌋₊).filter fun ℓ ↦ ℓ.Prime ∧ Y < (ℓ : ℝ)
  have heq : tailBadUnion Y N R₁ R₂ = ⋃ ℓ ∈ S, primeBadTripleSet ℓ N R₁ R₂ := by
    ext t
    simp only [mem_tailBadUnion_iff, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨ℓ, hℓ, hYℓ, ht⟩
      have hℓ_le : (ℓ : ℝ) ≤ Real.sqrt N := by
        by_contra hgt
        push Not at hgt
        have hemp := primeBadTripleSet_eq_empty_of_gt (R₁ := R₁) hℓ hNpos.le
          (lt_of_le_of_lt hR₂_le_sqrt hgt) hgt
        rw [hemp] at ht
        exact ht
      exact ⟨ℓ, ⟨⟨hℓ.one_le, Nat.le_floor hℓ_le⟩, hℓ, hYℓ⟩, ht⟩
    · rintro ⟨ℓ, ⟨_, hℓ, hYℓ⟩, ht⟩
      exact ⟨ℓ, hℓ, hYℓ, ht⟩
  have hncard_le : ((tailBadUnion Y N R₁ R₂).ncard : ℝ) ≤
      ∑ ℓ ∈ S, ((primeBadTripleSet ℓ N R₁ R₂).ncard : ℝ) := by
    rw [heq]
    exact_mod_cast ncard_biUnion_finset_le S (fun ℓ ↦ primeBadTripleSet ℓ N R₁ R₂)
      (fun ℓ _ ↦ finite_primeBadTripleSet ℓ N R₁ R₂)
  have hsum_bd : ∑ ℓ ∈ S, ((primeBadTripleSet ℓ N R₁ R₂).ncard : ℝ) ≤
      C * N * (∑ ℓ ∈ S, ((ℓ : ℝ) ^ ((4 : ℝ) / 3))⁻¹) + C * (S.card : ℝ) * Real.sqrt N := by
    calc ∑ ℓ ∈ S, ((primeBadTripleSet ℓ N R₁ R₂).ncard : ℝ)
        ≤ ∑ ℓ ∈ S, C * (N / (ℓ : ℝ) ^ ((4 : ℝ) / 3) + Real.sqrt N) := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          exact hprime ℓ (Finset.mem_filter.mp hℓ).2.1 N hNpos.le
      _ = C * N * (∑ ℓ ∈ S, ((ℓ : ℝ) ^ ((4 : ℝ) / 3))⁻¹) + C * (S.card : ℝ) * Real.sqrt N := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            div_eq_mul_inv, ← mul_assoc, ← Finset.mul_sum]
          ring
  have hsub_tsum : ∑ ℓ ∈ S, ((ℓ : ℝ) ^ ((4 : ℝ) / 3))⁻¹ ≤
      ∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
    let emb : { ℓ : ℕ // ℓ ∈ S } → { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) } :=
      fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    have hemb_inj : Function.Injective emb := fun x y h ↦
      Subtype.ext (congrArg (fun z : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) } ↦ z.1) h)
    let F : Finset { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) } :=
      S.attach.map ⟨emb, hemb_inj⟩
    have hF_eq : ∑ ℓ ∈ S, ((ℓ : ℝ) ^ ((4 : ℝ) / 3))⁻¹ =
        ∑ x ∈ F, ((x.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, emb]
      exact (Finset.sum_attach S fun ℓ ↦ ((ℓ : ℝ) ^ ((4 : ℝ) / 3))⁻¹).symm
    rw [hF_eq]
    exact (summable_tailPrimeRpow Y).sum_le_tsum F (fun x _ ↦ by positivity)
  have hScard_le : (S.card : ℝ) ≤ (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) := by
    have hsub_rng : S ⊆ (Finset.range (⌊Real.sqrt N⌋₊ + 1)).filter Nat.Prime := by
      intro ℓ hℓ
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hℓ ⊢
      exact ⟨by omega, hℓ.2.1⟩
    have hle : S.card ≤ ((Finset.range (⌊Real.sqrt N⌋₊ + 1)).filter Nat.Prime).card :=
      Finset.card_le_card hsub_rng
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact_mod_cast hle
  have htot : ((tailBadUnion Y N R₁ R₂).ncard : ℝ) ≤
      C * N * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) +
      C * (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) * Real.sqrt N := by
    have h1 : C * N * (∑ ℓ ∈ S, ((ℓ : ℝ) ^ ((4 : ℝ) / 3))⁻¹) ≤
        C * N * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
      mul_le_mul_of_nonneg_left hsub_tsum (by positivity)
    have h2 : C * (S.card : ℝ) * Real.sqrt N ≤
        C * (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) * Real.sqrt N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScard_le hC) hsqrt_pos.le
    linarith
  calc ((tailBadUnion Y N R₁ R₂).ncard : ℝ) / N
      ≤ (C * N * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) +
          C * (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) * Real.sqrt N) / N :=
        div_le_div_of_nonneg_right htot hNpos.le
    _ = C * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) +
        C * ((Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) / Real.sqrt N) := by
        rw [add_div]
        congr 1
        · field_simp [hNpos.ne']
        · have hsqrt_div : Real.sqrt N / N = (Real.sqrt N)⁻¹ := by
            rw [div_eq_iff hNpos.ne', inv_mul_eq_div, eq_div_iff hsqrt_pos.ne',
              Real.mul_self_sqrt hNpos.le]
          rw [mul_div_assoc, hsqrt_div, div_eq_mul_inv]; ring

/-- Lemma 4.10 (`Apr_14.tex`), asymptotic `1 / log N` form via Chebyshev's prime-counting bound,
uniform over all `Y : ℝ`. -/
theorem eventually_tailBadUnion_div_le {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ,
      ((tailBadUnion Y N R₁ R₂).ncard : ℝ) / N ≤
        C * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) +
        C / Real.log N := by
  obtain ⟨C, hC, hbd⟩ := card_tailBadUnion_le hR₁ hR₂
  let K : ℝ := max C (C * (2 * (Real.log 4 + 1)))
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hCK : C ≤ K := le_max_left _ _
  have hCK2 : C * (2 * (Real.log 4 + 1)) ≤ K := le_max_right _ _
  refine ⟨K, hK, ?_⟩
  have hcheb : ∀ᶠ N : ℝ in atTop,
      (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) ≤
        (Real.log 4 + 1) * Real.sqrt N / Real.log (Real.sqrt N) :=
    tendsto_sqrt_atTop.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one)
  filter_upwards [hcheb, eventually_ge_atTop (max (4 : ℝ) (R₂ ^ 2))] with N hpi hNmax Y
  have hN4 : (4 : ℝ) ≤ N := le_trans (le_max_left _ _) hNmax
  have hNR₂ : R₂ ^ 2 ≤ N := le_trans (le_max_right _ _) hNmax
  have hNpos : 0 < N := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog_sqrt : Real.log (Real.sqrt N) = Real.log N / 2 := Real.log_sqrt hNpos.le
  have hpi_div : (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) / Real.sqrt N ≤
      2 * (Real.log 4 + 1) / Real.log N := by
    rw [hlog_sqrt] at hpi
    have h1 := div_le_div_of_nonneg_right hpi hsqrt_pos.le
    calc (Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) / Real.sqrt N
        ≤ (Real.log 4 + 1) * Real.sqrt N / (Real.log N / 2) / Real.sqrt N := h1
      _ = 2 * (Real.log 4 + 1) / Real.log N := by field_simp [hsqrt_pos.ne', hlogN_pos.ne']
  have htsum_nn : 0 ≤ ∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }),
      ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ := tsum_nonneg fun _ ↦ by positivity
  have hstep := hbd Y N hNR₂
  have h1 : C * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) ≤
      K * (∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹) :=
    mul_le_mul_of_nonneg_right hCK htsum_nn
  have h2 : C * ((Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) / Real.sqrt N) ≤ K / Real.log N := by
    calc C * ((Nat.primeCounting ⌊Real.sqrt N⌋₊ : ℝ) / Real.sqrt N)
        ≤ C * (2 * (Real.log 4 + 1) / Real.log N) := mul_le_mul_of_nonneg_left hpi_div hC
      _ = C * (2 * (Real.log 4 + 1)) / Real.log N := by ring
      _ ≤ K / Real.log N := div_le_div_of_nonneg_right hCK2 hlogN_pos.le
  linarith

/-- The tail prime `p`-series `∑_{ℓ > Y, ℓ prime} ℓ^(-4/3)` tends to `0` as `Y → ∞`. -/
theorem tendsto_tailPrimeRpowSum :
    Tendsto
      (fun Y : ℝ ↦
        ∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹)
      atTop (nhds 0) := by
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) ^ ((4 : ℝ) / 3))⁻¹
  have hf_sum : Summable f := Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun _ ↦ by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, f n) atTop (nhds (∑' n, f n)) :=
    hf_sum.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨s₀, hs₀⟩ := hhas (ε / 2) (by linarith)
  refine ⟨(s₀.sup id : ℕ) + 1, fun Y hY ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  have htsum_le : ∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ Y < (ℓ : ℝ) }), f ℓ.1 ≤
      (∑' n, f n) - ∑ n ∈ s₀, f n := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ hf_nn _) fun F ↦ ?_
    let G : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint G s₀ := by
      rw [Finset.disjoint_left]
      intro n hnG hns₀
      rw [Finset.mem_map] at hnG
      rcases hnG with ⟨⟨m, hm⟩, _, rfl⟩
      have hm_le : m ≤ s₀.sup id := Finset.le_sup (f := id) hns₀
      have hm_leR : (m : ℝ) ≤ (s₀.sup id : ℕ) := by exact_mod_cast hm_le
      linarith [hm.2]
    have hsumG : ∑ x ∈ F, f x.1 = ∑ n ∈ G, f n := by
      rw [Finset.sum_map]; rfl
    have hunion : ∑ n ∈ G, f n + ∑ n ∈ s₀, f n = ∑ n ∈ G ∪ s₀, f n :=
      (Finset.sum_union hdisj).symm
    have hle : ∑ n ∈ G ∪ s₀, f n ≤ ∑' n, f n :=
      hf_sum.sum_le_tsum (G ∪ s₀) (fun n _ ↦ hf_nn n)
    linarith
  have hs₀_dist := hs₀ s₀ le_rfl
  rw [Real.dist_eq] at hs₀_dist
  have hdiff_lt : (∑' n, f n) - ∑ n ∈ s₀, f n < ε / 2 := by
    have := abs_lt.mp hs₀_dist
    linarith
  linarith

/-! ### Section 5: Proposition 4.11 (asymptotic density of carefree triples) -/

private lemma alphaTrue_nonneg (b : ℕ) : 0 ≤ alphaTrue b := by
  by_cases hsb : Squarefree b
  · rw [alphaTrue_of_squarefree hsb]
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _) ?_
    exact Finset.prod_nonneg fun ℓ _ ↦ by positivity
  · rw [alphaTrue_of_not_squarefree hsb]

/-- Proposition 4.11 (`Apr_14.tex`): exact asymptotic density of carefree triples in
`R_{ℤ³}(N, R₁, R₂)` with `a * b^2 * c^3 ≡ τ (mod 32)`, for every residue class `τ : ZMod 32` and
`R₁, R₂ ≥ 1`. -/
theorem tendsto_carefreeTripleSet_div (τ : ZMod 32) {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    Tendsto
      (fun N : ℝ ↦ ((carefreeTripleSet τ N R₁ R₂).ncard : ℝ) / N)
      atTop
      (nhds ((carefreeEulerOdd / (2 * 1024)) * Real.log R₁ *
        ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b)) := by
  set B : ℝ := (1 / (2 * 1024)) * Real.log R₁ *
    ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b
  have hB_nn : 0 ≤ B := by
    have hlog : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
    have hsum : 0 ≤ ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (Nat.cast_nonneg _) (alphaTrue_nonneg b)
    positivity
  have hL_eq : (carefreeEulerOdd / (2 * 1024)) * Real.log R₁ *
      ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b =
      carefreeEulerOdd * B := by
    simp only [B]; ring
  rw [hL_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, htail_ev⟩ := eventually_tailBadUnion_div_le hR₁ hR₂
  have hprod_tendsto : Tendsto (fun Y : ℕ ↦ oddPrimePartialProd Y * B) atTop
      (nhds (carefreeEulerOdd * B)) :=
    tendsto_oddPrimePartialProd.mul_const B
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.mp hprod_tendsto) (ε / 3) (by linarith)
  have htail_sum_tendsto : Tendsto
      (fun Y : ℕ ↦ C * ∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ (Y : ℝ) < (ℓ : ℝ) }),
        ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹)
      atTop (nhds 0) := by
    simpa using (tendsto_tailPrimeRpowSum.comp tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨Y₂, hY₂⟩ := (Metric.tendsto_atTop.mp htail_sum_tendsto) (ε / 3) (by linarith)
  let Y : ℕ := max (max Y₁ Y₂) (⌊R₂⌋₊ + 3)
  have hY_ge1 : Y₁ ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hY_ge2 : Y₂ ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hY_geR₂ : R₂ ≤ (Y : ℝ) := by
    have hlt : R₂ < (⌊R₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R₂
    have hle : ⌊R₂⌋₊ + 3 ≤ Y := le_max_right _ _
    have hleR : (⌊R₂⌋₊ : ℝ) + 3 ≤ (Y : ℝ) := by exact_mod_cast hle
    linarith
  have hprod_close : oddPrimePartialProd Y * B - carefreeEulerOdd * B < ε / 3 := by
    have h := hY₁ Y hY_ge1
    rw [Real.dist_eq] at h
    exact (abs_lt.mp h).2
  have htail_close : C * ∑' (ℓ : { ℓ : ℕ // ℓ.Prime ∧ (Y : ℝ) < (ℓ : ℝ) }),
      ((ℓ.1 : ℝ) ^ ((4 : ℝ) / 3))⁻¹ < ε / 3 := by
    have h := hY₂ Y hY_ge2
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity))] at h
    exact h
  have hdiv_n : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℝ) ≤ R₂ → ℓ ∣ oddPrimeProd Y := by
    intro ℓ hℓ hℓ2 hℓR₂
    have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have hℓ_leY : ℓ ≤ Y := by exact_mod_cast le_trans hℓR₂ hY_geR₂
    rw [oddPrimeProd_def]
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_ge3, hℓ_leY⟩, hℓ⟩)
  have hn_tendsto := tendsto_nCarefreeTripleSet_div
    (odd_oddPrimeProd Y) (squarefree_oddPrimeProd Y) τ hR₁ hR₂ hdiv_n
  have hn_lim_eq :
      (1 / (2 * 1024)) * Real.log R₁ *
        (∏ ℓ ∈ (oddPrimeProd Y).primeFactors, (1 - 3 / (ℓ : ℝ) ^ 2 + 2 / (ℓ : ℝ) ^ 3)) *
        (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (nCarefreeCountPerB τ b : ℝ) * alphaTrue b) =
      oddPrimePartialProd Y * B := by
    rw [primeFactors_oddPrimeProd, ← oddPrimePartialProd_def]
    simp only [B]; ring
  rw [hn_lim_eq] at hn_tendsto
  have hn_ev : ∀ᶠ N : ℝ in atTop,
      |((nCarefreeTripleSet (oddPrimeProd Y) τ N R₁ R₂).ncard : ℝ) / N -
        oddPrimePartialProd Y * B| < ε / 3 := by
    have h := (Metric.tendsto_atTop.mp hn_tendsto) (ε / 3) (by linarith)
    rcases h with ⟨N₁, hN₁⟩
    filter_upwards [eventually_ge_atTop N₁] with N hN
    simpa [Real.dist_eq] using hN₁ N hN
  have hlog_ev : ∀ᶠ N : ℝ in atTop, C / Real.log N < ε / 3 := by
    have h0 : Tendsto (fun N : ℝ ↦ C / Real.log N) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul C
    exact (tendsto_order.mp h0).2 (ε / 3) (by linarith)
  have hcomb : ∀ᶠ N : ℝ in atTop,
      |((carefreeTripleSet τ N R₁ R₂).ncard : ℝ) / N - carefreeEulerOdd * B| < ε := by
    filter_upwards [hn_ev, htail_ev, hlog_ev, eventually_ge_atTop (1 : ℝ)]
      with N hN_n hN_tail hN_log hN1
    have hNpos : 0 < N := by linarith
    have hsub_up : ((carefreeTripleSet τ N R₁ R₂).ncard : ℝ) / N ≤
        ((nCarefreeTripleSet (oddPrimeProd Y) τ N R₁ R₂).ncard : ℝ) / N := by
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      exact_mod_cast Set.ncard_le_ncard
        (carefreeTripleSet_subset_nCarefreeTripleSet (oddPrimeProd Y) τ N R₁ R₂)
        (finite_nCarefreeTripleSet (oddPrimeProd Y) τ N R₁ R₂)
    have hsub_lo : ((nCarefreeTripleSet (oddPrimeProd Y) τ N R₁ R₂).ncard : ℝ) / N ≤
        ((carefreeTripleSet τ N R₁ R₂).ncard : ℝ) / N +
        ((tailBadUnion (Y : ℝ) N R₁ R₂).ncard : ℝ) / N := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      have h1 := Set.ncard_le_ncard
        (nCarefreeTripleSet_subset_carefree_union_tailBad Y τ N R₁ R₂)
        ((finite_carefreeTripleSet τ N R₁ R₂).union (finite_tailBadUnion (Y : ℝ) N R₁ R₂))
      have h2 := Set.ncard_union_le
        (carefreeTripleSet τ N R₁ R₂) (tailBadUnion (Y : ℝ) N R₁ R₂)
      exact_mod_cast h1.trans h2
    have htail_N := hN_tail (Y : ℝ)
    have heuler_le : carefreeEulerOdd * B ≤ oddPrimePartialProd Y * B :=
      mul_le_mul_of_nonneg_right (carefreeEulerOdd_le_oddPrimePartialProd Y) hB_nn
    have hn_abs := abs_lt.mp hN_n
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcomb
  exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN⟩

end Papers.arxiv_2506_23766
