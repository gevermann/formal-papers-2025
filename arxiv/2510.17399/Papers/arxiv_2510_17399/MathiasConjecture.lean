module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17399.Defs

import PaperLib.SetTheory.Descriptive.SuslinBaire
import Mathlib.Topology.MetricSpace.Polish

/-!
# Proof of Mathias' Conjecture, Silver's Theorem, and Mathias' Analytic Theorem

This module formalizes Section 2 and the classical analytic consequences from Section 1 of
`arXiv:2510.17399v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disjointification of a sequence in a MAD family** (`disjointifySeq`): given an injective
   sequence `A : ℕ → Descriptive.InfSubNat` with pairwise finite intersections, replacing each
   `A n` by `A'_n = A_n \ ⋃_{i < n} A_i` produces a pairwise disjoint sequence of infinite sets.
2. **Diagonal coding map** (`tildeMap`): sends `z : Descriptive.InfSubNat` to
   `{A'_{z(2n)}(z(2n+1)) : n ∈ ℕ}`, together with continuity (`continuous_tildeMap`).
3. **Claims 1 and 2** (`claim_one`, `claim_two`): for any `w : Descriptive.InfSubNat`, there
   exists `y ∈ [w]^∞` and `B ∈ 𝒜` with `tildeMap A' y ⊆ B`, and there exists `y ∈ [w]^∞` and
   `B ∈ 𝒜` such that both `B ∩ tildeMap A' y` and `tildeMap A' y \ B` are infinite.
4. **Pointclass membership and Mathias' conjecture** (`pSet`, `pSet_mem_pointclass`,
   `no_dedekindInfinite_madFamily_of_ramsey`, `no_madFamily_of_ramsey`): for any good pointclass
   `Γ` with the Ramsey property, there is no Dedekind-infinite MAD family (and hence no MAD
   family) in `Γ`.
5. **Silver's theorem and Mathias' analytic theorem** (`analyticSet_isCompletelyRamsey`,
   `analyticSet_hasRamseyProperty`, `pointclassHasRamseyProperty_analyticSet`,
   `no_analytic_madFamily`), together with joint non-vacuity witnesses for
   `MeasureTheory.AnalyticSet` and `exists_isMadFamily`.

## Source correspondence

- `mybibtex.tex`:
  - Section 1, line 52 (Silver's theorem): `analyticSet_isCompletelyRamsey`,
    `analyticSet_hasRamseyProperty`, `pointclassHasRamseyProperty_analyticSet`.
  - Section 1, lines 63–65 (Theorem 1): `no_madFamily_of_ramsey`.
  - Section 1, line 67 (Mathias' analytic theorem): `no_analytic_madFamily`.
  - Section 2, lines 78–81 (Theorem 2): `no_dedekindInfinite_madFamily_of_ramsey`.
  - Section 2, lines 85–86 (disjointification): `disjointifySeq`.
  - Section 2, lines 90–91 (diagonal coding map): `tildeMap`, `continuous_tildeMap`.
  - Section 2, lines 97–112 (Claim 1): `claim_one`.
  - Section 2, lines 115–135 (Claim 2): `claim_two`.
  - Section 2, lines 137–154 (`P ∈ Γ` and non-Ramseyness): `pSet`, `pSet_mem_pointclass`.
-/

public section

namespace Papers.arxiv_2510_17399

/-! ### 1. Disjointification of an injective sequence in a MAD family -/

private lemma disjointifySeq_infinite (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite) (n : ℕ) :
    ((A n : Set ℕ) \ ⋃ i ∈ Finset.range n, (A i : Set ℕ)).Infinite := by
  have hsub :
      (A n : Set ℕ) \ ⋃ i ∈ Finset.range n, (A i : Set ℕ) =
        (A n : Set ℕ) \ ⋃ i ∈ Finset.range n, ((A n : Set ℕ) ∩ (A i : Set ℕ)) := by
    ext k
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_inter_iff]
    constructor
    · rintro ⟨hk, hnot⟩
      exact ⟨hk, fun ⟨i, hi, _, hki⟩ ↦ hnot ⟨i, hi, hki⟩⟩
    · rintro ⟨hk, hnot⟩
      exact ⟨hk, fun ⟨i, hi, hki⟩ ↦ hnot ⟨i, hi, hk, hki⟩⟩
  rw [hsub]
  refine (A n).infinite.sdiff ((Finset.range n).finite_toSet.biUnion fun i hi ↦ ?_)
  exact hfin (Nat.ne_of_gt (Finset.mem_range.mp hi))

/-- Replace a sequence `A : ℕ → Descriptive.InfSubNat` having pairwise finite intersections by
`A'_n = A_n \ ⋃_{i < n} A_i`, yielding a pairwise disjoint sequence of infinite subsets of `ℕ`. -/
def disjointifySeq (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite)
    (n : ℕ) : Descriptive.InfSubNat :=
  ⟨(A n : Set ℕ) \ ⋃ i ∈ Finset.range n, (A i : Set ℕ), disjointifySeq_infinite A hfin n⟩

lemma disjointifySeq_def (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite) (n : ℕ) :
    (disjointifySeq A hfin n).carrier =
      (A n : Set ℕ) \ ⋃ i ∈ Finset.range n, (A i : Set ℕ) :=
  (rfl)

@[simp, grind =]
lemma coe_disjointifySeq (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite) (n : ℕ) :
    (disjointifySeq A hfin n : Set ℕ) =
      (A n : Set ℕ) \ ⋃ i ∈ Finset.range n, (A i : Set ℕ) :=
  disjointifySeq_def A hfin n

@[simp, grind =]
lemma mem_disjointifySeq_iff {A : ℕ → Descriptive.InfSubNat}
    {hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite} {n k : ℕ} :
    k ∈ disjointifySeq A hfin n ↔ k ∈ A n ∧ ∀ i < n, k ∉ A i := by
  rw [← SetLike.mem_coe, coe_disjointifySeq]
  simp

theorem disjointifySeq_subset (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite) (n : ℕ) :
    (disjointifySeq A hfin n : Set ℕ) ⊆ (A n : Set ℕ) := by
  intro k hk
  exact (mem_disjointifySeq_iff.mp hk).1

theorem disjointifySeq_disjoint_of_lt (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite) {m n : ℕ} (hmn : m < n) :
    Disjoint (disjointifySeq A hfin n : Set ℕ) (A m : Set ℕ) :=
  Set.disjoint_left.mpr fun _ hk hkm ↦ (mem_disjointifySeq_iff.mp hk).2 m hmn hkm

theorem pairwise_disjoint_disjointifySeq (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite) :
    Pairwise fun m n ↦
      Disjoint (disjointifySeq A hfin m : Set ℕ) (disjointifySeq A hfin n : Set ℕ) := by
  intro m n hne
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact ((disjointifySeq_disjoint_of_lt A hfin hmn).mono_right
      (disjointifySeq_subset A hfin m)).symm
  · exact (disjointifySeq_disjoint_of_lt A hfin hnm).mono_right (disjointifySeq_subset A hfin n)

/-- Any injective sequence inside a MAD family has pairwise finite intersections. -/
theorem pairwise_finite_inter_of_isMadFamily {𝒜 : Set Descriptive.InfSubNat}
    (h𝒜 : IsMadFamily 𝒜) {A : ℕ → Descriptive.InfSubNat} (hA : ∀ n : ℕ, A n ∈ 𝒜)
    (hinj : Function.Injective A) :
    Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite :=
  fun _ _ hne ↦ h𝒜.finite_inter (hA _) (hA _) (hinj.ne hne)

/-! ### 2. Diagonal coding map `tildeMap` and continuity -/

private lemma tildeMap_infinite (A : ℕ → Descriptive.InfSubNat) (z : Descriptive.InfSubNat) :
    (Set.range fun n : ℕ ↦ (A (z.enum (2 * n))).enum (z.enum (2 * n + 1))).Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun M ↦ ?_
  refine ⟨(A (z.enum (2 * M))).enum (z.enum (2 * M + 1)), ⟨M, rfl⟩, ?_⟩
  have h1 : 2 * M + 1 ≤ z.enum (2 * M + 1) := z.le_enum (2 * M + 1)
  have h2 : z.enum (2 * M + 1) ≤ (A (z.enum (2 * M))).enum (z.enum (2 * M + 1)) :=
    (A (z.enum (2 * M))).le_enum (z.enum (2 * M + 1))
  omega

/-- The diagonal coding map `tildeMap A z` representing `{A_{z(2n)}(z(2n+1)) : n ∈ ℕ}`. -/
noncomputable def tildeMap (A : ℕ → Descriptive.InfSubNat) (z : Descriptive.InfSubNat) :
    Descriptive.InfSubNat :=
  ⟨Set.range fun n : ℕ ↦ (A (z.enum (2 * n))).enum (z.enum (2 * n + 1)), tildeMap_infinite A z⟩

lemma tildeMap_def (A : ℕ → Descriptive.InfSubNat) (z : Descriptive.InfSubNat) :
    (tildeMap A z).carrier =
      Set.range fun n : ℕ ↦ (A (z.enum (2 * n))).enum (z.enum (2 * n + 1)) :=
  (rfl)

@[simp, grind =]
lemma coe_tildeMap (A : ℕ → Descriptive.InfSubNat) (z : Descriptive.InfSubNat) :
    (tildeMap A z : Set ℕ) =
      Set.range fun n : ℕ ↦ (A (z.enum (2 * n))).enum (z.enum (2 * n + 1)) :=
  tildeMap_def A z

@[simp, grind =]
lemma mem_tildeMap_iff {A : ℕ → Descriptive.InfSubNat} {z : Descriptive.InfSubNat} {k : ℕ} :
    k ∈ tildeMap A z ↔ ∃ n : ℕ, (A (z.enum (2 * n))).enum (z.enum (2 * n + 1)) = k := by
  rw [← SetLike.mem_coe, coe_tildeMap, Set.mem_range]

private lemma mem_tildeMap_iff_exists_lt (A : ℕ → Descriptive.InfSubNat)
    (z : Descriptive.InfSubNat) (k : ℕ) :
    k ∈ tildeMap A z ↔
      ∃ n ∈ Finset.range k, (A (z.enum (2 * n))).enum (z.enum (2 * n + 1)) = k := by
  rw [mem_tildeMap_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : 2 * n + 1 ≤ z.enum (2 * n + 1) := z.le_enum (2 * n + 1)
    have h2 : z.enum (2 * n + 1) ≤ (A (z.enum (2 * n))).enum (z.enum (2 * n + 1)) :=
      (A (z.enum (2 * n))).le_enum (z.enum (2 * n + 1))
    refine ⟨n, Finset.mem_range.mpr (by omega), hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- The diagonal coding map `tildeMap A : Descriptive.InfSubNat → Descriptive.InfSubNat` is
continuous in the Polish topology. -/
@[continuity, fun_prop]
theorem continuous_tildeMap (A : ℕ → Descriptive.InfSubNat) : Continuous (tildeMap A) := by
  rw [Descriptive.InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro k
  let g : ℕ × ℕ → ℕ := fun p ↦ (A p.1).enum p.2
  let φ : ℕ → Descriptive.InfSubNat → ℕ :=
    fun n z ↦ (A (z.enum (2 * n))).enum (z.enum (2 * n + 1))
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦ by
    have hcomp : φ n = g ∘ fun z ↦ (z.enum (2 * n), z.enum (2 * n + 1)) := rfl
    rw [hcomp]
    exact continuous_of_discreteTopology.comp
      ((Descriptive.InfSubNat.continuous_enum (2 * n)).prodMk
        (Descriptive.InfSubNat.continuous_enum (2 * n + 1)))
  have hset :
      {z : Descriptive.InfSubNat | k ∈ tildeMap A z} =
        ⋃ n ∈ Finset.range k, φ n ⁻¹' {k} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_tildeMap_iff_exists_lt, Set.mem_iUnion, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff, exists_prop, φ]
  have hclopen : IsClopen {z : Descriptive.InfSubNat | k ∈ tildeMap A z} := by
    rw [hset]
    exact (Finset.range k).finite_toSet.isClopen_biUnion fun n _ ↦
      (isClopen_discrete ({k} : Set ℕ)).preimage (hφ_cont n)
  refine continuous_discrete_rng.mpr fun b ↦ ?_
  cases b
  · have hpre :
        (fun z : Descriptive.InfSubNat ↦ (tildeMap A z).toCantor k) ⁻¹' {false} =
          {z : Descriptive.InfSubNat | k ∈ tildeMap A z}ᶜ := by
      ext z
      simp [Descriptive.InfSubNat.toCantor_eq_false_iff]
    exact hpre ▸ hclopen.isClosed.isOpen_compl
  · have hpre :
        (fun z : Descriptive.InfSubNat ↦ (tildeMap A z).toCantor k) ⁻¹' {true} =
          {z : Descriptive.InfSubNat | k ∈ tildeMap A z} := by
      ext z
      simp [Descriptive.InfSubNat.toCantor_eq_true_iff]
    exact hpre ▸ hclopen.isOpen

private lemma finite_inter_tildeMap_disjointifySeq (A : ℕ → Descriptive.InfSubNat)
    (hfin : Pairwise fun m n ↦ ((A m : Set ℕ) ∩ (A n : Set ℕ)).Finite)
    (w : Descriptive.InfSubNat) (n : ℕ) :
    ((tildeMap (disjointifySeq A hfin) w : Set ℕ) ∩ (A n : Set ℕ)).Finite := by
  let g : ℕ → ℕ := fun k ↦
    (disjointifySeq A hfin (w.enum (2 * k))).enum (w.enum (2 * k + 1))
  have hsub :
      (tildeMap (disjointifySeq A hfin) w : Set ℕ) ∩ (A n : Set ℕ) ⊆
        g '' (Finset.range (n + 1) : Set ℕ) := by
    rintro x ⟨hx_t, hx_An⟩
    rcases mem_tildeMap_iff.mp hx_t with ⟨k, rfl⟩
    have hmem_disj : g k ∈ disjointifySeq A hfin (w.enum (2 * k)) :=
      (disjointifySeq A hfin (w.enum (2 * k))).enum_mem (w.enum (2 * k + 1))
    have hle : w.enum (2 * k) ≤ n := by
      by_contra! hgt
      exact (mem_disjointifySeq_iff.mp hmem_disj).2 n hgt hx_An
    have hk : 2 * k ≤ n := (w.le_enum (2 * k)).trans hle
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  exact ((Finset.range (n + 1)).finite_toSet.image g).subset hsub

/-! ### 3. Claim 1 and Claim 2 -/

/-- **Claim 1** (`mybibtex.tex:97-112`): for any MAD family `𝒜`, sequence `A'`, and
`w : Descriptive.InfSubNat`, there exist `y ∈ [w]^∞` and `B ∈ 𝒜` with `tildeMap A' y ⊆ B`. -/
theorem claim_one {𝒜 : Set Descriptive.InfSubNat} (h𝒜 : IsMadFamily 𝒜)
    (A' : ℕ → Descriptive.InfSubNat) (w : Descriptive.InfSubNat) :
    ∃ y ∈ Descriptive.infSubCube w, ∃ B ∈ 𝒜, (tildeMap A' y : Set ℕ) ⊆ (B : Set ℕ) := by
  obtain ⟨B, hB𝒜, hBinf⟩ := h𝒜.exists_infinite_inter (tildeMap A' w)
  let g : ℕ → ℕ := fun k ↦ (A' (w.enum (2 * k))).enum (w.enum (2 * k + 1))
  let K : Set ℕ := {k : ℕ | g k ∈ B}
  have hK_inf : K.Infinite := by
    intro hK_fin
    have himg : (tildeMap A' w : Set ℕ) ∩ (B : Set ℕ) ⊆ g '' K := by
      rintro m ⟨hm_t, hm_B⟩
      rcases mem_tildeMap_iff.mp hm_t with ⟨k, rfl⟩
      exact ⟨k, hm_B, rfl⟩
    exact hBinf ((hK_fin.image g).subset himg)
  let n_seq : ℕ → ℕ := Nat.nth (· ∈ K)
  have hn_strict : StrictMono n_seq := Nat.nth_strictMono hK_inf
  have hn_mem : ∀ k : ℕ, g (n_seq k) ∈ B := fun k ↦ Nat.nth_mem_of_infinite hK_inf k
  let f : ℕ → ℕ := fun m ↦ if m % 2 = 0 then w.enum (2 * n_seq (m / 2))
    else w.enum (2 * n_seq (m / 2) + 1)
  have hf_even : ∀ k : ℕ, f (2 * k) = w.enum (2 * n_seq k) := fun k ↦ by
    have hd : (2 * k) / 2 = k := by omega
    have hm : (2 * k) % 2 = 0 := by omega
    simp [f, hd, hm]
  have hf_odd : ∀ k : ℕ, f (2 * k + 1) = w.enum (2 * n_seq k + 1) := fun k ↦ by
    have hd : (2 * k + 1) / 2 = k := by omega
    have hm : (2 * k + 1) % 2 = 1 := by omega
    simp [f, hd, hm]
  have hf_strict : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, hf_even k, hf_odd k, w.enum_lt_enum]
      omega
    · rw [hf_odd k, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hf_even (k + 1), w.enum_lt_enum]
      have hlt : n_seq k < n_seq (k + 1) := hn_strict (Nat.lt_succ_self k)
      omega
  let y : Descriptive.InfSubNat := Descriptive.InfSubNat.ofStrictMono f hf_strict
  refine ⟨y, Descriptive.mem_infSubCube_iff.mpr ?_, B, hB𝒜, ?_⟩
  · rw [Descriptive.InfSubNat.coe_ofStrictMono]
    rintro _ ⟨m, rfl⟩
    dsimp [f]
    split_ifs <;> exact w.enum_mem _
  · intro x hx
    rcases mem_tildeMap_iff.mp hx with ⟨k, rfl⟩
    simp only [y, Descriptive.InfSubNat.enum_ofStrictMono]
    rw [hf_even k, hf_odd k]
    exact hn_mem k

private lemma exists_gt_enum_notMem_of_finite_inter (A' : ℕ → Descriptive.InfSubNat)
    (w₁ B : Descriptive.InfSubNat) (hfin_B : ∀ n : ℕ, ((B : Set ℕ) ∩ (A' n : Set ℕ)).Finite)
    (k₀ : ℕ) :
    ∃ k₁ : ℕ, k₀ < k₁ ∧ (A' (w₁.enum k₀)).enum (w₁.enum k₁) ∉ B := by
  let n : ℕ := w₁.enum k₀
  let ψ : ℕ → ℕ := fun k ↦ (A' n).enum (w₁.enum k)
  have hψ : StrictMono ψ := (A' n).strictMono_enum.comp w₁.strictMono_enum
  have hInf : (ψ '' {k : ℕ | k₀ < k}).Infinite :=
    (Set.Ioi_infinite k₀).image hψ.injective.injOn
  by_contra! hsub
  have himg : ψ '' {k : ℕ | k₀ < k} ⊆ (B : Set ℕ) ∩ (A' n : Set ℕ) := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨hsub k hk, (A' n).enum_mem (w₁.enum k)⟩
  exact hInf ((hfin_B n).subset himg)

private noncomputable def mkBlock (A' : ℕ → Descriptive.InfSubNat) (w₁ B : Descriptive.InfSubNat)
    (hfin_B : ∀ n : ℕ, ((B : Set ℕ) ∩ (A' n : Set ℕ)).Finite) (L : ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  let k₀ : ℕ := 2 * L
  let k₁ : ℕ := Classical.choose (exists_gt_enum_notMem_of_finite_inter A' w₁ B hfin_B k₀)
  (k₀, k₁, 2 * (k₁ + 1), 2 * (k₁ + 1) + 1)

private lemma mkBlock_spec (A' : ℕ → Descriptive.InfSubNat) (w₁ B : Descriptive.InfSubNat)
    (hfin_B : ∀ n : ℕ, ((B : Set ℕ) ∩ (A' n : Set ℕ)).Finite) (L : ℕ) :
    let b := mkBlock A' w₁ B hfin_B L
    L ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 = 2 * (b.2.1 + 1) ∧
      b.2.2.2 = 2 * (b.2.1 + 1) + 1 ∧ (A' (w₁.enum b.1)).enum (w₁.enum b.2.1) ∉ B := by
  have hk :=
    Classical.choose_spec (exists_gt_enum_notMem_of_finite_inter A' w₁ B hfin_B (2 * L))
  exact ⟨by dsimp [mkBlock]; omega, hk.1, by dsimp [mkBlock]; omega, rfl, rfl, hk.2⟩

private lemma tildeTerm_injective {A' : ℕ → Descriptive.InfSubNat}
    (hdisj : Pairwise fun m n ↦ Disjoint (A' m : Set ℕ) (A' n : Set ℕ))
    (y : Descriptive.InfSubNat) (s : ℕ → ℕ) (hs : Function.Injective s) :
    Function.Injective fun m ↦ (A' (y.enum (2 * s m))).enum (y.enum (2 * s m + 1)) := by
  intro m₁ m₂ hEq
  dsimp only at hEq
  by_contra hne
  have hidx_ne : y.enum (2 * s m₁) ≠ y.enum (2 * s m₂) :=
    y.enum_injective.ne fun h ↦ hne (hs (by omega))
  have hm1 : (A' (y.enum (2 * s m₁))).enum (y.enum (2 * s m₁ + 1)) ∈
      (A' (y.enum (2 * s m₁)) : Set ℕ) := (A' _).enum_mem _
  have hm2 : (A' (y.enum (2 * s m₂))).enum (y.enum (2 * s m₂ + 1)) ∈
      (A' (y.enum (2 * s m₂)) : Set ℕ) := (A' _).enum_mem _
  exact Set.disjoint_left.mp (hdisj hidx_ne) hm1 (hEq ▸ hm2)

/-- **Claim 2** (`mybibtex.tex:115-135`): for any MAD family `𝒜`, injective sequence
`A : ℕ → 𝒜` with disjointified sequence `A'`, and `w : Descriptive.InfSubNat`, there exist
`y ∈ [w]^∞` and `B ∈ 𝒜` such that both `B ∩ tildeMap A' y` and `tildeMap A' y \ B` are
infinite. -/
theorem claim_two {𝒜 : Set Descriptive.InfSubNat} (h𝒜 : IsMadFamily 𝒜)
    {A : ℕ → Descriptive.InfSubNat} (hA : ∀ n : ℕ, A n ∈ 𝒜) (hinj : Function.Injective A)
    (w : Descriptive.InfSubNat) :
    ∃ y ∈ Descriptive.infSubCube w, ∃ B ∈ 𝒜,
      ((B : Set ℕ) ∩
          (tildeMap (disjointifySeq A (pairwise_finite_inter_of_isMadFamily h𝒜 hA hinj))
            y : Set ℕ)).Infinite ∧
        ((tildeMap (disjointifySeq A (pairwise_finite_inter_of_isMadFamily h𝒜 hA hinj))
            y : Set ℕ) \ (B : Set ℕ)).Infinite := by
  let hfin := pairwise_finite_inter_of_isMadFamily h𝒜 hA hinj
  let A' := disjointifySeq A hfin
  have hdisj : Pairwise fun m n ↦ Disjoint (A' m : Set ℕ) (A' n : Set ℕ) :=
    pairwise_disjoint_disjointifySeq A hfin
  obtain ⟨w₁, hw₁, B, hB𝒜, hw₁B⟩ := claim_one h𝒜 A' w
  have hw₁_sub : (w₁ : Set ℕ) ⊆ (w : Set ℕ) := Descriptive.mem_infSubCube_iff.mp hw₁
  have hB_ne : ∀ n : ℕ, B ≠ A n := by
    intro n hEq
    have hinter_eq : (tildeMap A' w₁ : Set ℕ) ∩ (A n : Set ℕ) = (tildeMap A' w₁ : Set ℕ) :=
      Set.inter_eq_left.mpr (hEq ▸ hw₁B)
    exact (hinter_eq ▸ (tildeMap A' w₁).infinite) (finite_inter_tildeMap_disjointifySeq A hfin w₁ n)
  have hfin_B : ∀ n : ℕ, ((B : Set ℕ) ∩ (A' n : Set ℕ)).Finite := fun n ↦
    (h𝒜.finite_inter hB𝒜 (hA n) (hB_ne n)).subset
      (Set.inter_subset_inter_right _ (disjointifySeq_subset A hfin n))
  let blockSeq : ℕ → ℕ × ℕ × ℕ × ℕ :=
    Nat.rec (mkBlock A' w₁ B hfin_B 0) (fun _ b ↦ mkBlock A' w₁ B hfin_B (b.2.2.2 + 1))
  have hblock_spec : ∀ m : ℕ, ∃ L : ℕ, blockSeq m = mkBlock A' w₁ B hfin_B L := fun m ↦
    Nat.rec ⟨0, rfl⟩ (fun k _ ↦ ⟨(blockSeq k).2.2.2 + 1, rfl⟩) m
  let idxSeq : ℕ → ℕ := fun j ↦
    let b := blockSeq (j / 4)
    if j % 4 = 0 then b.1 else if j % 4 = 1 then b.2.1
    else if j % 4 = 2 then b.2.2.1 else b.2.2.2
  have hidx_strict : StrictMono idxSeq := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    obtain ⟨L, hL⟩ := hblock_spec (j / 4)
    obtain ⟨-, h01, h12, h2eq, h3eq, -⟩ := mkBlock_spec A' w₁ B hfin_B L
    have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hmod with hr | hr | hr | hr
    · simp only [idxSeq, hr, show (j + 1) / 4 = j / 4 by omega, show (j + 1) % 4 = 1 by omega, hL]
      split_ifs <;> first | contradiction | exact h01
    · simp only [idxSeq, hr, show (j + 1) / 4 = j / 4 by omega, show (j + 1) % 4 = 2 by omega, hL]
      split_ifs <;> first | contradiction | exact h12
    · simp only [idxSeq, hr, show (j + 1) / 4 = j / 4 by omega, show (j + 1) % 4 = 3 by omega, hL]
      split_ifs <;> first | contradiction | omega
    · simp only [idxSeq, hr, show (j + 1) / 4 = j / 4 + 1 by omega,
        show (j + 1) % 4 = 0 by omega]
      split_ifs <;> try contradiction
      have hsucc : blockSeq (j / 4 + 1) = mkBlock A' w₁ B hfin_B ((blockSeq (j / 4)).2.2.2 + 1) :=
        rfl
      rw [hsucc]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (mkBlock_spec A' w₁ B hfin_B ((blockSeq (j / 4)).2.2.2 + 1)).1
  let f : ℕ → ℕ := fun j ↦ w₁.enum (idxSeq j)
  have hf_strict : StrictMono f := w₁.strictMono_enum.comp hidx_strict
  let y : Descriptive.InfSubNat := Descriptive.InfSubNat.ofStrictMono f hf_strict
  have hy_sub : y ∈ Descriptive.infSubCube w := by
    rw [Descriptive.mem_infSubCube_iff, Descriptive.InfSubNat.coe_ofStrictMono]
    rintro _ ⟨j, rfl⟩
    exact hw₁_sub (w₁.enum_mem (idxSeq j))
  have hy_enum : ∀ j : ℕ, y.enum j = w₁.enum (idxSeq j) := fun j ↦ by simp [y, f]
  have hmod0 : ∀ m : ℕ, idxSeq (4 * m) = (blockSeq m).1 := fun m ↦ by
    simp [idxSeq, Nat.mul_div_right m (by decide : 0 < 4)]
  have hmod1 : ∀ m : ℕ, idxSeq (4 * m + 1) = (blockSeq m).2.1 := fun m ↦ by
    dsimp only [idxSeq]
    rw [show (4 * m + 1) / 4 = m by omega, show (4 * m + 1) % 4 = 1 by omega]
    split_ifs <;> first | contradiction | rfl
  have hmod2 : ∀ m : ℕ, idxSeq (4 * m + 2) = (blockSeq m).2.2.1 := fun m ↦ by
    dsimp only [idxSeq]
    rw [show (4 * m + 2) / 4 = m by omega, show (4 * m + 2) % 4 = 2 by omega]
    split_ifs <;> first | contradiction | rfl
  have hmod3 : ∀ m : ℕ, idxSeq (4 * m + 3) = (blockSeq m).2.2.2 := fun m ↦ by
    dsimp only [idxSeq]
    rw [show (4 * m + 3) / 4 = m by omega, show (4 * m + 3) % 4 = 3 by omega]
    split_ifs <;> first | contradiction | rfl
  refine ⟨y, hy_sub, B, hB𝒜, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem
        (tildeTerm_injective hdisj y (fun m ↦ 2 * m + 1) fun _ _ h ↦ by dsimp at h; omega)
        fun m ↦ ⟨?_, ?_⟩
    · obtain ⟨L, hL⟩ := hblock_spec m
      obtain ⟨-, -, -, h2eq, h3eq, -⟩ := mkBlock_spec A' w₁ B hfin_B L
      have h1 :
          y.enum (2 * (2 * m + 1)) = w₁.enum (2 * ((mkBlock A' w₁ B hfin_B L).2.1 + 1)) := by
        rw [show 2 * (2 * m + 1) = 4 * m + 2 by omega, hy_enum, hmod2 m, hL, h2eq]
      have h2 :
          y.enum (2 * (2 * m + 1) + 1) =
            w₁.enum (2 * ((mkBlock A' w₁ B hfin_B L).2.1 + 1) + 1) := by
        rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega, hy_enum, hmod3 m, hL, h3eq]
      rw [h1, h2]
      exact hw₁B (mem_tildeMap_iff.mpr ⟨(mkBlock A' w₁ B hfin_B L).2.1 + 1, rfl⟩)
    · exact mem_tildeMap_iff.mpr ⟨2 * m + 1, rfl⟩
  · refine Set.infinite_of_injective_forall_mem
        (tildeTerm_injective hdisj y (fun m ↦ 2 * m) fun _ _ h ↦ by dsimp at h; omega)
        fun m ↦ ⟨?_, ?_⟩
    · exact mem_tildeMap_iff.mpr ⟨2 * m, rfl⟩
    · obtain ⟨L, hL⟩ := hblock_spec m
      obtain ⟨-, -, -, -, -, hnot⟩ := mkBlock_spec A' w₁ B hfin_B L
      have h1 : y.enum (2 * (2 * m)) = w₁.enum (mkBlock A' w₁ B hfin_B L).1 := by
        rw [show 2 * (2 * m) = 4 * m by omega, hy_enum, hmod0 m, hL]
      have h2 : y.enum (2 * (2 * m) + 1) = w₁.enum (mkBlock A' w₁ B hfin_B L).2.1 := by
        rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega, hy_enum, hmod1 m, hL]
      rw [h1, h2]
      exact hnot

/-! ### 4. Proof of Mathias' conjecture (`pSet`, Theorems 2 and 1) -/

/-- The subset `P = {z ∈ [ℕ]^∞ | ∃ B ∈ 𝒜, tildeMap A' z ⊆ B}`. -/
def pSet (𝒜 : Set Descriptive.InfSubNat) (A' : ℕ → Descriptive.InfSubNat) :
    Set Descriptive.InfSubNat :=
  {z : Descriptive.InfSubNat | ∃ B ∈ 𝒜, (tildeMap A' z : Set ℕ) ⊆ (B : Set ℕ)}

lemma pSet_def (𝒜 : Set Descriptive.InfSubNat) (A' : ℕ → Descriptive.InfSubNat) :
    pSet 𝒜 A' = {z : Descriptive.InfSubNat | ∃ B ∈ 𝒜, (tildeMap A' z : Set ℕ) ⊆ (B : Set ℕ)} :=
  (rfl)

@[simp, grind =]
lemma mem_pSet_iff {𝒜 : Set Descriptive.InfSubNat} {A' : ℕ → Descriptive.InfSubNat}
    {z : Descriptive.InfSubNat} :
    z ∈ pSet 𝒜 A' ↔ ∃ B ∈ 𝒜, (tildeMap A' z : Set ℕ) ⊆ (B : Set ℕ) := by
  rw [pSet_def, Set.mem_ofPred_eq]

/-- If `Γ` is a good pointclass and `𝒜 ∈ Γ`, then `pSet 𝒜 A' ∈ Γ`. -/
theorem pSet_mem_pointclass {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {𝒜 : Set Descriptive.InfSubNat} (h𝒜 : Γ 𝒜) (A' : ℕ → Descriptive.InfSubNat) :
    Γ (pSet 𝒜 A') := by
  let E : ℕ → Set (Descriptive.InfSubNat × Descriptive.InfSubNat) := fun n ↦
    ((tildeMap A' ∘ Prod.fst) ⁻¹' {X : Descriptive.InfSubNat | n ∉ X}) ∪
      (Prod.snd ⁻¹' {X : Descriptive.InfSubNat | n ∈ X})
  have hE : ∀ n : ℕ, Γ (E n) := fun n ↦ by
    refine hΓ.clopen_mem (IsClopen.union ?_ ?_)
    · exact (Descriptive.InfSubNat.isClopen_setOf_notMem n).preimage
        ((continuous_tildeMap A').comp continuous_fst)
    · exact (Descriptive.InfSubNat.isClopen_setOf_mem n).preimage continuous_snd
  let R : Set (Descriptive.InfSubNat × Descriptive.InfSubNat) := ⋂ n : ℕ, E n
  have hR : Γ R := hΓ.iInter_mem hE
  let S : Set (Descriptive.InfSubNat × Descriptive.InfSubNat) := (Prod.snd ⁻¹' 𝒜) ∩ R
  have hS : Γ S := hΓ.inter_mem (hΓ.preimage_mem continuous_snd h𝒜) hR
  have himg : Prod.fst '' S = pSet 𝒜 A' := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_union, Set.mem_ofPred_eq, Function.comp_apply, Prod.exists, exists_and_right,
      exists_eq_right, mem_pSet_iff, S, R, E]
    constructor
    · rintro ⟨B, hB𝒜, hsub⟩
      exact ⟨B, hB𝒜, fun n hn ↦ (hsub n).resolve_left (not_not.mpr hn)⟩
    · rintro ⟨B, hB𝒜, hsub⟩
      refine ⟨B, hB𝒜, fun n ↦ ?_⟩
      by_cases hn : n ∈ tildeMap A' z
      · exact Or.inr (hsub hn)
      · exact Or.inl hn
  exact himg ▸ hΓ.image_mem continuous_fst hS

/-- **Theorem 2** (`mybibtex.tex:78-81`): if `Γ` is a good pointclass and every set in `Γ` has
the Ramsey property, then there is no Dedekind-infinite MAD family in `Γ`. -/
theorem no_dedekindInfinite_madFamily_of_ramsey {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    (hR : PointclassHasRamseyProperty Γ) (𝒜 : Set Descriptive.InfSubNat)
    (hdi : IsDedekindInfinite 𝒜) (h𝒜 : IsMadFamily 𝒜) : ¬ Γ 𝒜 := by
  intro hΓ𝒜
  obtain ⟨f, hf⟩ := isDedekindInfinite_iff.mp hdi
  let A : ℕ → Descriptive.InfSubNat := fun n ↦ (f n).1
  have hA : ∀ n : ℕ, A n ∈ 𝒜 := fun n ↦ (f n).2
  have hinj : Function.Injective A := fun m n hmn ↦ hf (Subtype.ext hmn)
  let hfin := pairwise_finite_inter_of_isMadFamily h𝒜 hA hinj
  let A' : ℕ → Descriptive.InfSubNat := disjointifySeq A hfin
  have hP : Γ (pSet 𝒜 A') := pSet_mem_pointclass hΓ hΓ𝒜 A'
  obtain ⟨w, hw | hw⟩ := hasRamseyProperty_iff.mp (pointclassHasRamseyProperty_iff.mp hR _ hP)
  · obtain ⟨y, hy, B₁, hB₁, hinf₁, hdiff_inf⟩ := claim_two h𝒜 hA hinj w
    obtain ⟨C, hC𝒜, hyC⟩ := mem_pSet_iff.mp (hw hy)
    let D : Descriptive.InfSubNat := ⟨(tildeMap A' y : Set ℕ) \ (B₁ : Set ℕ), hdiff_inf⟩
    obtain ⟨B₂, hB₂, hinf₂⟩ := h𝒜.exists_infinite_inter D
    have hne : B₁ ≠ B₂ := by
      obtain ⟨x, hxD, hxB₂⟩ := hinf₂.nonempty
      rintro rfl
      exact hxD.2 hxB₂
    have hCB₁ : ((C : Set ℕ) ∩ (B₁ : Set ℕ)).Infinite := by
      refine hinf₁.mono ?_
      rintro x ⟨hxB₁, hxt⟩
      exact ⟨hyC hxt, hxB₁⟩
    have hCB₂ : ((C : Set ℕ) ∩ (B₂ : Set ℕ)).Infinite := by
      refine hinf₂.mono ?_
      rintro x ⟨hxD, hxB₂⟩
      exact ⟨hyC hxD.1, hxB₂⟩
    have hEq₁ : C = B₁ := by
      by_contra hCne
      exact hCB₁ (h𝒜.finite_inter hC𝒜 hB₁ hCne)
    have hEq₂ : C = B₂ := by
      by_contra hCne
      exact hCB₂ (h𝒜.finite_inter hC𝒜 hB₂ hCne)
    exact hne (hEq₁.symm.trans hEq₂)
  · obtain ⟨y, hy, B, hB, hyB⟩ := claim_one h𝒜 A' w
    exact Set.disjoint_left.mp hw hy (mem_pSet_iff.mpr ⟨B, hB, hyB⟩)

/-- **Theorem 1** (`mybibtex.tex:63-65`): if `Γ` is a good pointclass and every set in `Γ` has
the Ramsey property, then there is no MAD family in `Γ`. -/
theorem no_madFamily_of_ramsey {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    (hR : PointclassHasRamseyProperty Γ) (𝒜 : Set Descriptive.InfSubNat) (h𝒜 : IsMadFamily 𝒜) :
    ¬ Γ 𝒜 :=
  no_dedekindInfinite_madFamily_of_ramsey hΓ hR 𝒜 h𝒜.isDedekindInfinite h𝒜

/-! ### 5. Silver's theorem and Mathias' analytic theorem -/

/-- **Silver's theorem** (`mybibtex.tex:52`, complete form): every analytic subset of
`Descriptive.InfSubNat` is completely Ramsey (`Descriptive.IsCompletelyRamsey`). -/
theorem analyticSet_isCompletelyRamsey {A : Set Descriptive.InfSubNat}
    (hA : MeasureTheory.AnalyticSet A) : Descriptive.IsCompletelyRamsey A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact Descriptive.isCompletelyRamsey_empty
  · obtain ⟨γ, hγ, hpol, g, hg, rfl⟩ :=
      MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hA
    rcases hne with ⟨_, ⟨z₀, rfl⟩⟩
    let _ : TopologicalSpace γ := hγ
    let _ : PolishSpace γ := hpol
    have _ : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → Descriptive.InfSubNat := g ∘ e
    have hf_cont : Continuous f := hg.comp he_cont
    have hrange : Set.range g = Set.range f := (he_surj.range_comp g).symm
    rw [hrange]
    let P : List ℕ → Set Descriptive.InfSubNat := fun s ↦
      closure (f '' {α : ℕ → ℕ | ∀ i (hi : i < s.length), α i = s[i]})
    have hP : ∀ s : List ℕ,
        @BaireMeasurableSet Descriptive.InfSubNat
          Descriptive.InfSubNat.ellentuckTopology (P s) := by
      intro s
      have hopen :
          @IsOpen Descriptive.InfSubNat Descriptive.InfSubNat.ellentuckTopology (P s)ᶜ :=
        Descriptive.InfSubNat.ellentuckTopology_le_instTopologicalSpace _
          isClosed_closure.isOpen_compl
      exact @BaireMeasurableSet.of_compl Descriptive.InfSubNat
        Descriptive.InfSubNat.ellentuckTopology (P s)
        (@IsOpen.baireMeasurableSet Descriptive.InfSubNat
          Descriptive.InfSubNat.ellentuckTopology (P s)ᶜ hopen)
    have hEq : Set.range f =
        {x : Descriptive.InfSubNat |
          ∃ α : ℕ → ℕ, ∀ n : ℕ, x ∈ P (List.ofFn fun i : Fin n ↦ α i)} := by
      ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq, P]
      constructor
      · rintro ⟨α, rfl⟩
        refine ⟨α, fun n ↦ subset_closure ⟨α, ?_, rfl⟩⟩
        intro i hi
        simp
      · rintro ⟨α, hα⟩
        refine ⟨α, ?_⟩
        by_contra hne_fx
        obtain ⟨U, V, hU, hV, hxU, hfV, hdisj⟩ := t2_separation (Ne.symm hne_fx)
        rcases isOpen_pi_iff.mp (hV.preimage hf_cont) α hfV with ⟨I, u, hu, hIsub⟩
        let n : ℕ := I.sup id + 1
        have hsub_compl :
            f '' {β : ℕ → ℕ |
              ∀ i (hi : i < (List.ofFn fun j : Fin n ↦ α j).length),
                β i = (List.ofFn fun j : Fin n ↦ α j)[i]} ⊆ Uᶜ := by
          rintro _ ⟨β, hβ, rfl⟩
          have hβV : f β ∈ V := hIsub fun i hiI ↦ by
            have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI)
            have hi_len : i < (List.ofFn fun j : Fin n ↦ α j).length := by
              rw [List.length_ofFn]
              exact hi_lt
            have hbi : β i = α i := (hβ i hi_len).trans (List.getElem_ofFn hi_len)
            rw [hbi]
            exact (hu i hiI).2
          exact Set.disjoint_right.mp hdisj hβV
        have hcl_sub : P (List.ofFn fun j : Fin n ↦ α j) ⊆ Uᶜ :=
          hU.isClosed_compl.closure_subset_iff.mpr hsub_compl
        exact hcl_sub (hα n) hxU
    rw [hEq]
    exact Descriptive.isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology.mpr
      (@Descriptive.baireMeasurableSet_of_suslinScheme Descriptive.InfSubNat
        Descriptive.InfSubNat.ellentuckTopology P hP)

/-- **Silver's theorem** (`mybibtex.tex:52`, Ramsey-cube form): every analytic subset of
`Descriptive.InfSubNat` has the Ramsey property. -/
theorem analyticSet_hasRamseyProperty {A : Set Descriptive.InfSubNat}
    (hA : MeasureTheory.AnalyticSet A) : HasRamseyProperty A :=
  hasRamseyProperty_of_isCompletelyRamsey (analyticSet_isCompletelyRamsey hA)

/-- The pointclass of analytic sets satisfies `PointclassHasRamseyProperty`. -/
theorem pointclassHasRamseyProperty_analyticSet :
    PointclassHasRamseyProperty
      (fun {X} [TopologicalSpace X] ↦ @MeasureTheory.AnalyticSet X _) :=
  pointclassHasRamseyProperty_iff.mpr fun _ hA ↦ analyticSet_hasRamseyProperty hA

/-- Joint non-vacuity sanity check: `MeasureTheory.AnalyticSet` satisfies both
`IsGoodPointclass` and `PointclassHasRamseyProperty`. -/
theorem analyticSet_satisfies_goodPointclass_and_ramsey :
    IsGoodPointclass.{0} (fun {X} [TopologicalSpace X] ↦ @MeasureTheory.AnalyticSet X _) ∧
      PointclassHasRamseyProperty
        (fun {X} [TopologicalSpace X] ↦ @MeasureTheory.AnalyticSet X _) :=
  ⟨IsGoodPointclass.isGoodPointclass_analyticSet, pointclassHasRamseyProperty_analyticSet⟩

/-- **Mathias' analytic theorem** (`mybibtex.tex:67`): there is no analytic MAD family on
`Descriptive.InfSubNat`. -/
theorem no_analytic_madFamily (𝒜 : Set Descriptive.InfSubNat) (h𝒜 : IsMadFamily 𝒜) :
    ¬ MeasureTheory.AnalyticSet 𝒜 :=
  no_madFamily_of_ramsey IsGoodPointclass.isGoodPointclass_analyticSet
    pointclassHasRamseyProperty_analyticSet 𝒜 h𝒜

/-- Joint non-vacuity check with `exists_isMadFamily`: MAD families exist under standard Lean
axioms, and none of them is analytic. -/
theorem exists_madFamily_not_analytic :
    ∃ 𝒜 : Set Descriptive.InfSubNat, IsMadFamily 𝒜 ∧ ¬ MeasureTheory.AnalyticSet 𝒜 := by
  obtain ⟨𝒜, h𝒜⟩ := exists_isMadFamily
  exact ⟨𝒜, h𝒜, no_analytic_madFamily 𝒜 h𝒜⟩

attribute [nolint defsWithUnderscore] disjointifySeq pSet tildeMap

end Papers.arxiv_2510_17399
