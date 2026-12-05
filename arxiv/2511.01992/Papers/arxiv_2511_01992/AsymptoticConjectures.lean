module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2511_01992.PermutationCounts

/-!
# Asymptotic Symmetry Conjectures, Equivalences, and Polynomial Decay

Formalization of Conjectures 4, 5, and 6 of Singh, Zhang, and Hildebrand together with their
proved asymptotic equivalences and implications in Section 6: (1) canonical `Prop` predicates
`NontrivialSymmetryConjecture`, `ExceptionalDensityFourConjecture`,
`ExceptionalLogGrowthFourConjecture`, `ExceptionalFourConjecture`, and
`ExceptionalDensityConjecture`; (2) asymptotic full-measure of duplicate-free strings in
`{1, …, N}^n` and the unconditional equivalence
`ExceptionalDensityConjecture ↔ NontrivialSymmetryConjecture`; and (3) polynomial decay
`N ^ c * exceptionalTupleDensity N 4 → 0` (`c < 3`) and `ExceptionalDensityFourConjecture` from
`ExceptionalLogGrowthFourConjecture` under standard Lean axioms.

## Main declarations

`NontrivialSymmetryConjecture`, `ExceptionalDensityFourConjecture`,
`ExceptionalLogGrowthFourConjecture`, `ExceptionalFourConjecture`, `ExceptionalDensityConjecture`,
`card_filter_nodup_digitCubeFinset`, `tendsto_nodup_cube_proportion`,
`exceptionalTupleCount_le_and_cubeNontrivialSymmetryCount_le`,
`exceptionalDensityConjecture_iff_nontrivialSymmetryConjecture`,
`tendsto_rpow_mul_exceptionalTupleDensity_four_of_logGrowth`,
`exceptionalDensityFourConjecture_of_logGrowth`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- Conjecture 4 (`\label{conj:nontrivial-symmetries}`, L624–633): `NontrivialSymmetryConjecture`.
- Conjecture 5 (`\label{conj:fN4}`, L2269–2278): `ExceptionalDensityFourConjecture`,
  `ExceptionalLogGrowthFourConjecture`, `ExceptionalFourConjecture`.
- Conjecture 6 (`\label{conj:deltaNn}`, L2358–2366): `ExceptionalDensityConjecture`.
- Section 6 equivalences and implications (L2138–2143, L2280–2283, L2354–2356):
  `tendsto_nodup_cube_proportion`, `exceptionalDensityConjecture_iff_nontrivialSymmetryConjecture`,
  `tendsto_rpow_mul_exceptionalTupleDensity_four_of_logGrowth`,
  `exceptionalDensityFourConjecture_of_logGrowth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function Set Topology

/-! ### 1. Asymptotic Symmetry Conjectures -/

section ConjecturePredicates

/-- Asymptotic cube-density conjecture: for every length `n ≥ 4`, the proportion of strings in
`{1, …, N}^n` possessing a nontrivial Gauss--Kuzmin symmetry tends to `0` as `N → ∞`. -/
def NontrivialSymmetryConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    Tendsto (fun N : ℕ ↦ (cubeNontrivialSymmetryCount N n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 0)

theorem nontrivialSymmetryConjecture_def :
    NontrivialSymmetryConjecture ↔
      ∀ n : ℕ, 4 ≤ n →
        Tendsto (fun N : ℕ ↦ (cubeNontrivialSymmetryCount N n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 0) := by
  rfl

@[simp, grind =]
theorem nontrivialSymmetryConjecture_iff :
    NontrivialSymmetryConjecture ↔
      ∀ n : ℕ, 4 ≤ n →
        Tendsto (fun N : ℕ ↦ (cubeNontrivialSymmetryCount N n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 0) := by
  rfl

/-- Asymptotic vanishing of the length-`4` exceptional-tuple density: `lim_{N → ∞} δ(N, 4) = 0`. -/
def ExceptionalDensityFourConjecture : Prop :=
  Tendsto (fun N : ℕ ↦ exceptionalTupleDensity N 4) atTop (𝓝 0)

theorem exceptionalDensityFourConjecture_def :
    ExceptionalDensityFourConjecture ↔
      Tendsto (fun N : ℕ ↦ exceptionalTupleDensity N 4) atTop (𝓝 0) := by
  rfl

@[simp, grind =]
theorem exceptionalDensityFourConjecture_iff :
    ExceptionalDensityFourConjecture ↔
      Tendsto (fun N : ℕ ↦ exceptionalTupleDensity N 4) atTop (𝓝 0) := by
  rfl

/-- Logarithmic linear-growth conjecture for length-`4` exceptional tuples:
`lim_{N → ∞} log f(N, 4) / log N = 1`. -/
def ExceptionalLogGrowthFourConjecture : Prop :=
  Tendsto (fun N : ℕ ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1)

theorem exceptionalLogGrowthFourConjecture_def :
    ExceptionalLogGrowthFourConjecture ↔
      Tendsto (fun N : ℕ ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ))
        atTop (𝓝 1) := by
  rfl

@[simp, grind =]
theorem exceptionalLogGrowthFourConjecture_iff :
    ExceptionalLogGrowthFourConjecture ↔
      Tendsto (fun N : ℕ ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ))
        atTop (𝓝 1) := by
  rfl

/-- Combined length-`4` exceptional-tuple conjecture asserting both asymptotic vanishing of
`δ(N, 4)` and logarithmic growth exponent `1` for `f(N, 4)`. -/
def ExceptionalFourConjecture : Prop :=
  ExceptionalDensityFourConjecture ∧ ExceptionalLogGrowthFourConjecture

theorem exceptionalFourConjecture_def :
    ExceptionalFourConjecture ↔
      ExceptionalDensityFourConjecture ∧ ExceptionalLogGrowthFourConjecture := by
  rfl

@[simp, grind =]
theorem exceptionalFourConjecture_iff :
    ExceptionalFourConjecture ↔
      ExceptionalDensityFourConjecture ∧ ExceptionalLogGrowthFourConjecture := by
  rfl

/-- Asymptotic vanishing conjecture for exceptional-tuple densities of every length `n ≥ 4`:
`lim_{N → ∞} δ(N, n) = 0`. -/
def ExceptionalDensityConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → Tendsto (fun N : ℕ ↦ exceptionalTupleDensity N n) atTop (𝓝 0)

theorem exceptionalDensityConjecture_def :
    ExceptionalDensityConjecture ↔
      ∀ n : ℕ, 4 ≤ n → Tendsto (fun N : ℕ ↦ exceptionalTupleDensity N n) atTop (𝓝 0) := by
  rfl

@[simp, grind =]
theorem exceptionalDensityConjecture_iff :
    ExceptionalDensityConjecture ↔
      ∀ n : ℕ, 4 ≤ n → Tendsto (fun N : ℕ ↦ exceptionalTupleDensity N n) atTop (𝓝 0) := by
  rfl

/-- `ExceptionalDensityConjecture` specializes at `n = 4` to `ExceptionalDensityFourConjecture`. -/
theorem exceptionalDensityFourConjecture_of_exceptionalDensityConjecture
    (h : ExceptionalDensityConjecture) : ExceptionalDensityFourConjecture :=
  exceptionalDensityFourConjecture_iff.mpr (exceptionalDensityConjecture_iff.mp h 4 le_rfl)

end ConjecturePredicates

/-! ### 2. Distinct-Digit Proportion and Conjecture Equivalences -/

section EquivalenceAndImplications

/-- Exact cardinality of duplicate-free strings in `digitCubeFinset N n`: `n! * N.choose n`. -/
theorem card_filter_nodup_digitCubeFinset (N n : ℕ) :
    ((digitCubeFinset N n).filter List.Nodup).card = n.factorial * N.choose n := by
  let D := (digitCubeFinset N n).filter List.Nodup
  have himg : D.image List.toFinset = (Finset.Icc 1 N).powersetCard n := by
    ext s
    simp only [D, Finset.mem_image, Finset.mem_filter, mem_digitCubeFinset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨a, ⟨⟨hlen, hbnd⟩, hnod⟩, rfl⟩
      exact ⟨fun d hd ↦ Finset.mem_Icc.mpr (hbnd d (List.mem_toFinset.mp hd)),
        by rw [List.toFinset_card_of_nodup hnod, hlen]⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨s.sort (· ≤ ·), ⟨⟨by rw [Finset.length_sort, hcard], fun d hd ↦
        Finset.mem_Icc.mp (hsub ((Finset.mem_sort _).mp hd))⟩, s.sort_nodup (· ≤ ·)⟩,
        s.sort_toFinset (· ≤ ·)⟩
  rw [Finset.card_eq_sum_card_image List.toFinset D, himg]
  have hfib : ∀ s ∈ (Finset.Icc 1 N).powersetCard n,
      (D.filter fun a ↦ a.toFinset = s).card = n.factorial := by
    intro s hs
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    let a₀ := s.sort (· ≤ ·)
    have ha₀_len : a₀.length = n := by rw [Finset.length_sort, hcard]
    have ha₀_nod : a₀.Nodup := s.sort_nodup (· ≤ ·)
    have hfeq : D.filter (fun a ↦ a.toFinset = s) =
        (Finset.univ : Finset (Equiv.Perm (Fin a₀.length))).image (permuteString a₀) := by
      ext a
      simp only [D, Finset.mem_filter, mem_digitCubeFinset, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hnod⟩, htof⟩
        have hperm : a.Perm a₀ :=
          (List.perm_ext_iff_of_nodup hnod ha₀_nod).mpr fun x ↦ by
            rw [← List.mem_toFinset, htof, Finset.mem_sort]
        exact perm_iff_exists_permuteString.mp hperm
      · rintro ⟨σ, rfl⟩
        have hperm := perm_permuteString a₀ σ
        refine ⟨⟨⟨by rw [hperm.length_eq, ha₀_len], fun d hd ↦ ?_⟩,
          hperm.nodup_iff.mpr ha₀_nod⟩, ?_⟩
        · exact Finset.mem_Icc.mp (hsub ((Finset.mem_sort _).mp (hperm.subset hd)))
        · ext x
          rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_sort]
    rw [hfeq, Finset.card_image_of_injective _ (permuteString_injective_of_nodup ha₀_nod),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ha₀_len]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul, mul_comm]

private lemma descFactorial_cast_eq_prod (N n : ℕ) (hN : n ≤ N) :
    (N.descFactorial n : ℝ) = ∏ k ∈ Finset.range n, ((N : ℝ) - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih (by omega)]
    have hm : m ≤ N := by omega
    push_cast [hm]
    ring

/-- The proportion `n! * N.choose n / N^n` of duplicate-free strings in `{1, …, N}^n` converges to
`1` as `N → ∞`. -/
theorem tendsto_nodup_cube_proportion (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 1) := by
  have hprod : ∀ m : ℕ,
      Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range m, (1 - (k : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      have hterm : Tendsto (fun N : ℕ ↦ 1 - (m' : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N : ℕ ↦ (m' : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa [Finset.prod_range_succ] using ih.mul hterm
  refine (hprod n).congr' ?_
  filter_upwards [eventually_ge_atTop (max n 1)] with N hN
  have hn : n ≤ N := le_of_max_le_left hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (le_of_max_le_right hN)
  have hcast : (n.factorial * N.choose n : ℝ) = ∏ k ∈ Finset.range n, ((N : ℝ) - k) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose N n,
      descFactorial_cast_eq_prod N n hn]
  rw [hcast]
  have hpow : (N : ℝ) ^ n = ∏ _k ∈ Finset.range n, (N : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [sub_div, div_self hpos.ne']

/-- Combinatorial sandwiching of `cubeNontrivialSymmetryCount N n` by `exceptionalTupleCount N n`:
`f(N, n) ≤ cubeNontrivialSymmetryCount N n` and
`cubeNontrivialSymmetryCount N n ≤ n! * f(N, n) + (N^n - n! * N.choose n)`. -/
theorem exceptionalTupleCount_le_and_cubeNontrivialSymmetryCount_le (N n : ℕ) :
    exceptionalTupleCount N n ≤ cubeNontrivialSymmetryCount N n ∧
      cubeNontrivialSymmetryCount N n ≤
        n.factorial * exceptionalTupleCount N n + (N ^ n - n.factorial * N.choose n) := by
  let C := digitCubeFinset N n
  let D := C.filter List.Nodup
  let E : Set (Finset ℕ) := {s ∈ ((Finset.Icc 1 N).powersetCard n : Set (Finset ℕ)) |
    ∃ b : List ℕ, b.Perm (s.sort (· ≤ ·)) ∧ HasNontrivialSymmetry b}
  have hE_fin : E.Finite := (Finset.finite_toSet _).subset fun _ h ↦ h.1
  have hf_eq : exceptionalTupleCount N n = E.ncard :=
    exceptionalTupleCount_eq_ncard_hasNontrivialSymmetry N n
  have hcube_eq :
      {a : List ℕ | a.length = n ∧ (∀ d ∈ a, 1 ≤ d ∧ d ≤ N) ∧ HasNontrivialSymmetry a} =
      {a ∈ (C : Set (List ℕ)) | HasNontrivialSymmetry a} := by
    ext a
    dsimp only [C]
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_digitCubeFinset, and_assoc]
  let S_nod : Set (List ℕ) := {a ∈ (D : Set (List ℕ)) | HasNontrivialSymmetry a}
  let S_dup : Set (List ℕ) := {a ∈ ((C \ D : Finset (List ℕ)) : Set (List ℕ)) |
    HasNontrivialSymmetry a}
  refine ⟨?_, ?_⟩
  · rw [hf_eq, cubeNontrivialSymmetryCount_def, hcube_eq]
    have := Classical.decPred (· ∈ E)
    refine Set.ncard_le_ncard_of_injOn (fun s ↦
      if hs : s ∈ E then hs.2.choose else []) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
      ((Finset.finite_toSet C).subset fun _ h ↦ h.1)
    · simp only [hs, ↓reduceDIte]
      obtain ⟨hs_pow, hex⟩ := hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hs_pow)
      obtain ⟨hperm, hsym⟩ := hex.choose_spec
      refine ⟨Finset.mem_coe.mpr (mem_digitCubeFinset.mpr ⟨?_, fun d hd ↦ ?_⟩), hsym⟩
      · rw [hperm.length_eq, Finset.length_sort, hcard]
      · exact Finset.mem_Icc.mp (hsub ((Finset.mem_sort _).mp (hperm.subset hd)))
    · simp only [hs₁, hs₂, ↓reduceDIte] at heq
      have hp₁ := hs₁.2.choose_spec.1
      have hp₂ := hs₂.2.choose_spec.1
      ext x
      rw [← Finset.mem_sort (· ≤ ·), ← hp₁.mem_iff, heq, hp₂.mem_iff, Finset.mem_sort (· ≤ ·)]
  · rw [cubeNontrivialSymmetryCount_def, hcube_eq]
    have hsplit : {a ∈ (C : Set (List ℕ)) | HasNontrivialSymmetry a} ⊆ S_nod ∪ S_dup := by
      intro a ⟨haC, hsym⟩
      by_cases hnod : a.Nodup
      · exact Or.inl ⟨Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp haC, hnod⟩), hsym⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp haC,
          fun hd ↦ hnod (Finset.mem_filter.mp hd).2⟩), hsym⟩
    have hS_nod_fin : S_nod.Finite := (Finset.finite_toSet D).subset fun _ h ↦ h.1
    have hS_dup_fin : S_dup.Finite := (Finset.finite_toSet (C \ D)).subset fun _ h ↦ h.1
    have hdup_le : S_dup.ncard ≤ N ^ n - n.factorial * N.choose n := by
      calc
        S_dup.ncard ≤ (((C \ D : Finset (List ℕ)) : Set (List ℕ))).ncard :=
          Set.ncard_le_ncard (fun _ h ↦ h.1) (Finset.finite_toSet _)
        _ = (C \ D).card := Set.ncard_coe_finset _
        _ = C.card - D.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset List.Nodup C)]
        _ = N ^ n - n.factorial * N.choose n := by
          rw [card_digitCubeFinset, card_filter_nodup_digitCubeFinset]
    have hnod_le : S_nod.ncard ≤ n.factorial * exceptionalTupleCount N n := by
      rw [hf_eq, ← hE_fin.coe_toFinset]
      let U : Finset (List ℕ) := hE_fin.toFinset.biUnion fun s ↦
        (Finset.univ : Finset (Equiv.Perm (Fin (s.sort (· ≤ ·)).length))).image
          (permuteString (s.sort (· ≤ ·)))
      have hsub_U : S_nod ⊆ (U : Set (List ℕ)) := by
        intro a ⟨haD, hsym⟩
        obtain ⟨haC, hnod⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp haD)
        obtain ⟨hlen, hbnd⟩ := mem_digitCubeFinset.mp haC
        have hs_pow : a.toFinset ∈ (Finset.Icc 1 N).powersetCard n :=
          Finset.mem_powersetCard.mpr
            ⟨fun d hd ↦ Finset.mem_Icc.mpr (hbnd d (List.mem_toFinset.mp hd)),
              by rw [List.toFinset_card_of_nodup hnod, hlen]⟩
        have hperm : a.Perm (a.toFinset.sort (· ≤ ·)) :=
          (List.perm_ext_iff_of_nodup hnod (a.toFinset.sort_nodup (· ≤ ·))).mpr fun x ↦ by
            rw [Finset.mem_sort, List.mem_toFinset]
        have hsE : a.toFinset ∈ hE_fin.toFinset :=
          hE_fin.mem_toFinset.mpr ⟨Finset.mem_coe.mpr hs_pow, ⟨a, hperm, hsym⟩⟩
        obtain ⟨σ, hσ⟩ := perm_iff_exists_permuteString.mp hperm
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a.toFinset, hsE,
          Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩⟩)
      calc
        S_nod.ncard ≤ (U : Set (List ℕ)).ncard := Set.ncard_le_ncard hsub_U (Finset.finite_toSet U)
        _ = U.card := Set.ncard_coe_finset U
        _ ≤ ∑ s ∈ hE_fin.toFinset,
            ((Finset.univ : Finset (Equiv.Perm (Fin (s.sort (· ≤ ·)).length))).image
              (permuteString (s.sort (· ≤ ·)))).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ hE_fin.toFinset, n.factorial := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsE := hE_fin.mem_toFinset.mp hs
          obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hsE.1)
          rw [Finset.card_image_of_injective _ (permuteString_injective_of_nodup (s.sort_nodup _)),
            Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.length_sort, hcard]
        _ = n.factorial * (hE_fin.toFinset : Set (Finset ℕ)).ncard := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_coe_finset]
    calc
      {a ∈ (C : Set (List ℕ)) | HasNontrivialSymmetry a}.ncard
        ≤ (S_nod ∪ S_dup).ncard := Set.ncard_le_ncard hsplit (hS_nod_fin.union hS_dup_fin)
      _ ≤ S_nod.ncard + S_dup.ncard := Set.ncard_union_le S_nod S_dup
      _ ≤ n.factorial * exceptionalTupleCount N n + (N ^ n - n.factorial * N.choose n) :=
        Nat.add_le_add hnod_le hdup_le

/-- Unconditional equivalence between `ExceptionalDensityConjecture` and
`NontrivialSymmetryConjecture`. -/
theorem exceptionalDensityConjecture_iff_nontrivialSymmetryConjecture :
    ExceptionalDensityConjecture ↔ NontrivialSymmetryConjecture := by
  rw [exceptionalDensityConjecture_iff, nontrivialSymmetryConjecture_iff]
  refine forall₂_congr fun n hn ↦ ?_
  have hprop := tendsto_nodup_cube_proportion n
  constructor
  · intro hδ
    have hupper : Tendsto (fun N : ℕ ↦
        ((n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) * exceptionalTupleDensity N n +
          (1 - (n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n)) atTop (𝓝 0) := by
      have h1 := hprop.mul hδ
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hprop
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with N using by positivity
    · filter_upwards [eventually_ge_atTop (max n 1)] with N hN
      have hnN : n ≤ N := le_of_max_le_left hN
      have hN1 : 1 ≤ N := le_of_max_le_right hN
      have hchoose_pos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hnN
      have hpow_pos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
      have hle_nat := (exceptionalTupleCount_le_and_cubeNontrivialSymmetryCount_le N n).2
      have hsub_le : n.factorial * N.choose n ≤ N ^ n := by
        rw [← card_filter_nodup_digitCubeFinset, ← card_digitCubeFinset]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hle_real : (cubeNontrivialSymmetryCount N n : ℝ) ≤
          (n.factorial : ℝ) * exceptionalTupleCount N n +
            ((N : ℝ) ^ n - (n.factorial * N.choose n : ℝ)) := by
        exact_mod_cast hle_nat
      rw [exceptionalTupleDensity_def]
      calc
        (cubeNontrivialSymmetryCount N n : ℝ) / (N : ℝ) ^ n
          ≤ ((n.factorial : ℝ) * exceptionalTupleCount N n +
              ((N : ℝ) ^ n - (n.factorial * N.choose n : ℝ))) / (N : ℝ) ^ n :=
          div_le_div_of_nonneg_right hle_real hpow_pos.le
        _ = ((n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) *
              ((exceptionalTupleCount N n : ℝ) / (N.choose n : ℝ)) +
            (1 - (n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) := by
          field_simp [hchoose_pos.ne', hpow_pos.ne']
  · intro hcube
    have hprod_zero : Tendsto (fun N : ℕ ↦
        ((n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) * exceptionalTupleDensity N n)
        atTop (𝓝 0) := by
      have hbound : Tendsto (fun N : ℕ ↦
          (n.factorial : ℝ) * ((cubeNontrivialSymmetryCount N n : ℝ) / (N : ℝ) ^ n))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hcube
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · filter_upwards with N
        have hd := (exceptionalTupleDensity_mem_Icc N n).1
        positivity
      · filter_upwards [eventually_ge_atTop (max n 1)] with N hN
        have hnN : n ≤ N := le_of_max_le_left hN
        have hN1 : 1 ≤ N := le_of_max_le_right hN
        have hchoose_pos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hnN
        have hpow_pos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
        have hle_f : (exceptionalTupleCount N n : ℝ) ≤ cubeNontrivialSymmetryCount N n := by
          exact_mod_cast (exceptionalTupleCount_le_and_cubeNontrivialSymmetryCount_le N n).1
        rw [exceptionalTupleDensity_def]
        have heq : ((n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) *
            ((exceptionalTupleCount N n : ℝ) / (N.choose n : ℝ)) =
            (n.factorial : ℝ) * ((exceptionalTupleCount N n : ℝ) / (N : ℝ) ^ n) := by
          field_simp [hchoose_pos.ne', hpow_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hle_f hpow_pos.le) (by positivity)
    have hdiv := hprod_zero.div hprop one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (max n 1)] with N hN
    have hnN : n ≤ N := le_of_max_le_left hN
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hchoose_pos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hnN
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
    have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hratio_ne : ((n.factorial * N.choose n : ℝ) / (N : ℝ) ^ n) ≠ 0 := by positivity
    exact mul_div_cancel_left₀ _ hratio_ne

/-- `ExceptionalLogGrowthFourConjecture` implies `O(N^{-c})` decay (`N ^ c * δ(N, 4) → 0`) for
every `c < 3`. -/
theorem tendsto_rpow_mul_exceptionalTupleDensity_four_of_logGrowth
    (hlog : ExceptionalLogGrowthFourConjecture) {c : ℝ} (hc : c < 3) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ c * exceptionalTupleDensity N 4) atTop (𝓝 0) := by
  rw [exceptionalLogGrowthFourConjecture_iff] at hlog
  let ε : ℝ := (3 - c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev_lt : ∀ᶠ N : ℕ in atTop,
      Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ) < 1 + ε :=
    hlog.eventually (gt_mem_nhds (by linarith))
  have hdecay : Tendsto (fun N : ℕ ↦ (384 : ℝ) * (N : ℝ) ^ (-ε)) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using tendsto_const_nhds.mul hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
  · filter_upwards with N
    have hd := (exceptionalTupleDensity_mem_Icc N 4).1
    positivity
  · filter_upwards [eventually_ge_atTop 8, hev_lt] with N hN hlt
    have hN_real : (8 : ℝ) ≤ N := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < N := by linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hf_pos_nat : 1 ≤ exceptionalTupleCount N 4 := by
      rw [← exceptionalTupleCount_four_four]
      exact exceptionalTupleCount_mono (by omega) 4
    have hf_pos : (0 : ℝ) < exceptionalTupleCount N 4 := by exact_mod_cast hf_pos_nat
    have hlog_lt : Real.log (exceptionalTupleCount N 4 : ℝ) <
        Real.log ((N : ℝ) ^ (1 + ε)) := by
      rw [Real.log_rpow hN_pos]
      exact (div_lt_iff₀ hlogN_pos).mp hlt
    have hf_le : (exceptionalTupleCount N 4 : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
      rw [← Real.exp_log hf_pos, ← Real.exp_log (Real.rpow_pos_of_pos hN_pos _)]
      exact (Real.exp_lt_exp.mpr hlog_lt).le
    have hchoose_ge : (N : ℝ) ^ 4 / 384 ≤ N.choose 4 := by
      have hdesc : 24 * N.choose 4 = N.descFactorial 4 :=
        (Nat.descFactorial_eq_factorial_mul_choose N 4).symm
      have hcast : (24 : ℝ) * (N.choose 4 : ℝ) =
          (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
        have hprod := descFactorial_cast_eq_prod N 4 (by omega)
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_one] at hprod
        push_cast at hprod
        have hd_real : ((N.descFactorial 4 : ℕ) : ℝ) = 24 * (N.choose 4 : ℝ) := by
          exact_mod_cast hdesc.symm
        linarith
      have h1 : (N : ℝ) / 2 ≤ (N : ℝ) - 3 := by linarith
      have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 := by linarith
      have h3 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
      have h4 : (N : ℝ) / 2 ≤ (N : ℝ) := by linarith
      have hp1 : ((N : ℝ) / 2) * ((N : ℝ) / 2) ≤ (N : ℝ) * ((N : ℝ) - 1) :=
        mul_le_mul h4 h3 (by positivity) (by linarith)
      have hp2 : ((N : ℝ) / 2) * ((N : ℝ) / 2) ≤ ((N : ℝ) - 2) * ((N : ℝ) - 3) :=
        mul_le_mul h2 h1 (by positivity) (by linarith)
      have hp : ((N : ℝ) / 2) ^ 4 ≤ (24 : ℝ) * (N.choose 4 : ℝ) := by
        have hm := mul_le_mul hp1 hp2 (by positivity) (by nlinarith)
        linarith
      linarith
    have hchoose_pos : (0 : ℝ) < N.choose 4 := by linarith [pow_pos hN_pos 4]
    rw [exceptionalTupleDensity_def]
    calc
      (N : ℝ) ^ c * ((exceptionalTupleCount N 4 : ℝ) / (N.choose 4 : ℝ))
        ≤ (N : ℝ) ^ c * ((N : ℝ) ^ (1 + ε) / ((N : ℝ) ^ 4 / 384)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN_pos.le c)
        exact (div_le_div_of_nonneg_right hf_le hchoose_pos.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by positivity) hchoose_ge)
      _ = (384 : ℝ) * ((N : ℝ) ^ c * (N : ℝ) ^ (1 + ε) * ((N : ℝ) ^ (4 : ℝ))⁻¹) := by
        have hr4 : (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ (4 : ℕ) := Real.rpow_natCast (N : ℝ) 4
        rw [hr4]
        ring
      _ = (384 : ℝ) * (N : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
        congr 2
        dsimp [ε]
        ring

/-- `ExceptionalLogGrowthFourConjecture` implies `ExceptionalDensityFourConjecture`. -/
theorem exceptionalDensityFourConjecture_of_logGrowth
    (hlog : ExceptionalLogGrowthFourConjecture) : ExceptionalDensityFourConjecture := by
  rw [exceptionalDensityFourConjecture_iff]
  have h0 := tendsto_rpow_mul_exceptionalTupleDensity_four_of_logGrowth hlog (c := 0) (by norm_num)
  simpa using h0

end EquivalenceAndImplications

end Papers.arxiv_2511_01992
