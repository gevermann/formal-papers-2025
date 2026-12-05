module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Menezes, Barbara Su, Xinze Feng,
   Yehya Farhat, Hamza Shili, Anastasios Kyrillidis, "TwIST: Rigging the Lottery in Transformers
   with Independent Subnetwork Training", arXiv:2511.03983 (v1),
   https://arxiv.org/abs/2511.03983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03983.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subnet Blueprint Generation, Aggregation, Masking, and Resource Formulas (`arXiv:2511.03983v1`)

This module formalizes the combinatorial, algebraic, and architectural results from Sections 3–4
and Appendix C of `arXiv:2511.03983v1` under standard Lean axioms:

1. **Subnet blueprint validity, size bounds, and Algorithm 1 (`sec:subnet_generator`)**:
   `isValidSubnetBlueprint`, `validSubnetBlueprint_size_bounds`, `algRoundRobinBlocks`,
   `algGenSubnetWith`, `algGenSubnet`, and `exists_validSubnetBlueprint_iff`.
2. **Aggregator and Masked TwIST equivalence (`sec:twist_variants`)**: parameter averaging
   `twistAggregateParam` (`twistAggregateParam_const`, `twistAggregateParam_unique`), plus masked
   FFN and MHA outputs `maskedFFNOutput` / `maskedMHAOutput` and exact equivalence to
   `ffnSubnet` / `mhaSubnet`.
3. **Parameter counts, memory, and communication (`sec:memory_and_communication`)**: GPT-2
   parameter-count formulas (`embdParamCount`, `attnLayerParamCount`, `ffnLayerParamCount`,
   `layerNormParamCount`, `transformerLayerParamCount`, `transformerLayerParamCountReal`,
   `transformerModelParamCount`), exact matches to `AffineLayer.paramCount`, asymptotic ratio
   bounds `subModelParamRatio_bounds`, and monotonicity for Adam memory and round communication.

## Source correspondence

- `submission.tex`: `alg:gen_subnet` (lines 268–301),
  Aggregator (`submission.tex:329-333`), Asymptotic Memory Ratio (`submission.tex:360-361`),
  Masked TwIST (`submission.tex:380-390`), and Appendix C (`sec:memory_and_communication`,
  lines 997–1007), `arXiv:2511.03983v1`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2511_03983

open NeuralNetwork

/-! ### Valid Subnet Blueprint, Size Bounds, and Algorithm 1 (`alg:gen_subnet`) -/

section SubnetBlueprint

/-- A subnet assignment `A : Fin S → Finset (Fin N_full)` is valid for `N_sub` blocks per subnet
and common block set `C` if every subnet contains `C`, every block in `Fin N_full` appears in at
least one subnet, and every subnet has cardinality `N_sub`. -/
def isValidSubnetBlueprint (N_full S N_sub : ℕ) (C : Finset (Fin N_full))
    (A : Fin S → Finset (Fin N_full)) : Prop :=
  (∀ s, C ⊆ A s) ∧ (∀ b : Fin N_full, ∃ s : Fin S, b ∈ A s) ∧ (∀ s, (A s).card = N_sub)

@[simp]
lemma isValidSubnetBlueprint_iff (N_full S N_sub : ℕ) (C : Finset (Fin N_full))
    (A : Fin S → Finset (Fin N_full)) :
    isValidSubnetBlueprint N_full S N_sub C A ↔
      (∀ s, C ⊆ A s) ∧ (∀ b : Fin N_full, ∃ s : Fin S, b ∈ A s) ∧
        (∀ s, (A s).card = N_sub) := by rfl

/-- Necessary size bounds for any valid subnet blueprint when `0 < S`
(`submission.tex:298-301`). -/
theorem validSubnetBlueprint_size_bounds {N_full S N_sub : ℕ} {C : Finset (Fin N_full)}
    {A : Fin S → Finset (Fin N_full)} (hS : 0 < S)
    (hA : isValidSubnetBlueprint N_full S N_sub C A) :
    N_sub ≤ N_full ∧ C.card ≤ N_sub ∧ N_full - C.card ≤ S * (N_sub - C.card) ∧
      N_full + (S - 1) * C.card ≤ S * N_sub ∧
      ((N_full : ℝ) + ((S : ℝ) - 1) * (C.card : ℝ)) / (S : ℝ) ≤ (N_sub : ℝ) := by
  obtain ⟨hC, hcov, hcard⟩ := hA
  let s₀ : Fin S := ⟨0, hS⟩
  have hsub_le : N_sub ≤ N_full := by rw [← hcard s₀]; simpa using (A s₀).card_le_univ
  have hC_le : C.card ≤ N_sub := by rw [← hcard s₀]; exact Finset.card_le_card (hC s₀)
  have hC_full : C.card ≤ N_full := hC_le.trans hsub_le
  have hsub_union : Finset.univ \ C ⊆ Finset.univ.biUnion (fun s : Fin S ↦ A s \ C) := by
    intro b hb
    obtain ⟨s, hs⟩ := hcov b
    exact Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ s, Finset.mem_sdiff.mpr ⟨hs, (Finset.mem_sdiff.mp hb).2⟩⟩
  have huniv_diff : (Finset.univ \ C).card = N_full - C.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    simp only [Finset.card_univ, Fintype.card_fin] at h; omega
  have hsdiff_card : ∀ s : Fin S, (A s \ C).card = N_sub - C.card := by
    intro s; have h := Finset.card_sdiff_add_card_eq_card (hC s); rw [hcard s] at h; omega
  have hdiff : N_full - C.card ≤ S * (N_sub - C.card) := by
    calc
      N_full - C.card = (Finset.univ \ C).card := huniv_diff.symm
      _ ≤ (Finset.univ.biUnion (fun s : Fin S ↦ A s \ C)).card := Finset.card_le_card hsub_union
      _ ≤ ∑ s : Fin S, (A s \ C).card := Finset.card_biUnion_le
      _ = S * (N_sub - C.card) := by simp [hsdiff_card]
  have hmul : N_full + (S - 1) * C.card ≤ S * N_sub := by
    have hS1 : S = (S - 1) + 1 := (Nat.sub_add_cancel hS).symm
    have hmul_sub : S * (N_sub - C.card) + S * C.card = S * N_sub := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hC_le]
    have hmul_C : S * C.card = (S - 1) * C.card + C.card := by
      conv_lhs => rw [hS1, Nat.add_mul, Nat.one_mul]
    omega
  have hreal : ((N_full : ℝ) + ((S : ℝ) - 1) * (C.card : ℝ)) / (S : ℝ) ≤ (N_sub : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hS)]
    have hcast : ((N_full + (S - 1) * C.card : ℕ) : ℝ) ≤ ((S * N_sub : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hS, Nat.cast_one, Nat.cast_mul] at hcast
    linarith
  exact ⟨hsub_le, hC_le, hdiff, hmul, hreal⟩

/-- Round-robin block assignment in Algorithm 1 (`alg:gen_subnet`, `submission.tex:276-281`):
assigns the common set `C` together with every remaining block `b` at index `i` in
`(Finset.univ \ C).sort (· ≤ ·)` satisfying `i % S = s.val`. -/
def algRoundRobinBlocks (N_full S : ℕ) (C : Finset (Fin N_full)) (s : Fin S) :
    Finset (Fin N_full) :=
  let l := (Finset.univ \ C).sort (· ≤ ·)
  C ∪ ((Finset.univ.filter fun i : Fin l.length ↦ i.val % S = s.val).image fun i ↦ l[i])

lemma algRoundRobinBlocks_def (N_full S : ℕ) (C : Finset (Fin N_full)) (s : Fin S) :
    algRoundRobinBlocks N_full S C s =
      let l := (Finset.univ \ C).sort (· ≤ ·)
      C ∪ ((Finset.univ.filter fun i : Fin l.length ↦ i.val % S = s.val).image
        fun i ↦ l[i]) := by rfl

@[simp]
lemma mem_algRoundRobinBlocks_iff (N_full S : ℕ) (C : Finset (Fin N_full)) (s : Fin S)
    (b : Fin N_full) :
    b ∈ algRoundRobinBlocks N_full S C s ↔
      b ∈ C ∨ ∃ i : Fin ((Finset.univ \ C).sort (· ≤ ·)).length,
        i.val % S = s.val ∧ ((Finset.univ \ C).sort (· ≤ ·))[i] = b := by
  simp [algRoundRobinBlocks_def]

/-- Common blocks `C` are always contained in `algRoundRobinBlocks`. -/
theorem subset_algRoundRobinBlocks (N_full S : ℕ) (C : Finset (Fin N_full)) (s : Fin S) :
    C ⊆ algRoundRobinBlocks N_full S C s := by
  rw [algRoundRobinBlocks_def]; exact Finset.subset_union_left

/-- When `0 < S`, every block `b : Fin N_full` is assigned to at least one subnet by
`algRoundRobinBlocks`. -/
theorem exists_mem_algRoundRobinBlocks {N_full S : ℕ} (C : Finset (Fin N_full)) (hS : 0 < S)
    (b : Fin N_full) : ∃ s : Fin S, b ∈ algRoundRobinBlocks N_full S C s := by
  by_cases hb : b ∈ C
  · exact ⟨⟨0, hS⟩, subset_algRoundRobinBlocks N_full S C ⟨0, hS⟩ hb⟩
  · have hmem : b ∈ (Finset.univ \ C).sort (· ≤ ·) :=
      (Finset.mem_sort (α := Fin N_full) (· ≤ ·)).mpr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
    obtain ⟨i, _, hi⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨i % S, Nat.mod_lt i hS⟩,
      (mem_algRoundRobinBlocks_iff N_full S C ⟨i % S, Nat.mod_lt i hS⟩ b).mpr
        (Or.inr ⟨⟨i, ‹_›⟩, rfl, hi⟩)⟩

/-- Under `0 < S` and the feasibility bound `N_full + (S - 1) * C.card ≤ S * N_sub`,
each round-robin block set has cardinality at most `N_sub`. -/
theorem card_algRoundRobinBlocks_le {N_full S N_sub : ℕ} (C : Finset (Fin N_full)) (hS : 0 < S)
    (hBound : N_full + (S - 1) * C.card ≤ S * N_sub) (s : Fin S) :
    (algRoundRobinBlocks N_full S C s).card ≤ N_sub := by
  have hC_full : C.card ≤ N_full := by simpa using C.card_le_univ
  have hS_C : S * C.card = (S - 1) * C.card + C.card := by
    have hS1 : S = (S - 1) + 1 := (Nat.sub_add_cancel hS).symm
    conv_lhs => rw [hS1, Nat.add_mul, Nat.one_mul]
  have hC_le : C.card ≤ N_sub := Nat.le_of_mul_le_mul_left (by omega) hS
  have hdiff : N_full - C.card ≤ S * (N_sub - C.card) := by
    have hmul_sub : S * (N_sub - C.card) + S * C.card = S * N_sub := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hC_le]
    omega
  let l := (Finset.univ \ C).sort (· ≤ ·)
  have hlen : l.length = N_full - C.card := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; rw [Finset.length_sort]; omega
  let F := Finset.univ.filter fun i : Fin l.length ↦ i.val % S = s.val
  have hF_le : F.card ≤ N_sub - C.card := by
    have hinj : Set.InjOn (fun i : Fin l.length ↦ i.val / S) (F : Set (Fin l.length)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hm₁ : i₁.val % S = s.val := (Finset.mem_filter.mp hi₁).2
      have hm₂ : i₂.val % S = s.val := (Finset.mem_filter.mp hi₂).2
      dsimp only at heq
      exact Fin.ext (by
        calc
          i₁.val = S * (i₁.val / S) + i₁.val % S := (Nat.div_add_mod i₁.val S).symm
          _ = S * (i₂.val / S) + i₂.val % S := by rw [heq, hm₁, hm₂]
          _ = i₂.val := Nat.div_add_mod i₂.val S)
    have hmaps : ∀ i ∈ F, i.val / S ∈ Finset.range (N_sub - C.card) := by
      intro i _
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (hlen ▸ hdiff))
    simpa using Finset.card_le_card_of_injOn (fun (i : Fin l.length) ↦ i.val / S) hmaps hinj
  rw [algRoundRobinBlocks_def]
  calc
    (C ∪ (F.image fun i ↦ l[i])).card ≤ C.card + (F.image fun i ↦ l[i]).card :=
      Finset.card_union_le _ _
    _ ≤ C.card + F.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ C.card + (N_sub - C.card) := Nat.add_le_add_left hF_le _
    _ = N_sub := Nat.add_sub_cancel' hC_le

/-- Algorithm 1 (`alg:gen_subnet`, `submission.tex:268-292`) parameterized by any padding selector
`choose` choosing `k` blocks from the remaining available set `avail = Finset.univ \ B_filled`,
returning strictly sorted lists of block indices for each subnet `s : Fin S`. -/
def algGenSubnetWith (N_full S N_sub : ℕ) (C : Finset (Fin N_full)) (hSub : N_sub ≤ N_full)
    (choose : (s : Fin S) → (avail : Finset (Fin N_full)) → (k : ℕ) →
      k ≤ avail.card → Finset (Fin N_full)) : Fin S → List (Fin N_full) :=
  fun s ↦
    let filled := algRoundRobinBlocks N_full S C s
    let avail := Finset.univ \ filled
    let k := N_sub - filled.card
    have hk : k ≤ avail.card := by
      have hcard : avail.card + filled.card = N_full := by
        simpa [avail] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ filled)
      omega
    (filled ∪ choose s avail k hk).sort (· ≤ ·)

lemma algGenSubnetWith_def (N_full S N_sub : ℕ) (C : Finset (Fin N_full))
    (hSub : N_sub ≤ N_full)
    (choose : (s : Fin S) → (avail : Finset (Fin N_full)) → (k : ℕ) →
      k ≤ avail.card → Finset (Fin N_full)) (s : Fin S) :
    algGenSubnetWith N_full S N_sub C hSub choose s =
      let filled := algRoundRobinBlocks N_full S C s
      let avail := Finset.univ \ filled
      let k := N_sub - filled.card
      (filled ∪ choose s avail k (by
        have hcard : avail.card + filled.card = N_full := by
          simpa [avail] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ filled)
        omega)).sort (· ≤ ·) := by rfl

lemma algGenSubnetWith_toFinset (N_full S N_sub : ℕ) (C : Finset (Fin N_full))
    (hSub : N_sub ≤ N_full)
    (choose : (s : Fin S) → (avail : Finset (Fin N_full)) → (k : ℕ) →
      k ≤ avail.card → Finset (Fin N_full)) (s : Fin S) :
    (algGenSubnetWith N_full S N_sub C hSub choose s).toFinset =
      algRoundRobinBlocks N_full S C s ∪
        choose s (Finset.univ \ algRoundRobinBlocks N_full S C s)
          (N_sub - (algRoundRobinBlocks N_full S C s).card) (by
            have hcard := Finset.card_sdiff_add_card_eq_card
              (Finset.subset_univ (algRoundRobinBlocks N_full S C s))
            simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega) := by
  rw [algGenSubnetWith_def]; exact Finset.sort_toFinset _ _

/-- Each output list of `algGenSubnetWith` is strictly increasing (`Pairwise (· < ·)`). -/
theorem algGenSubnetWith_pairwise_lt (N_full S N_sub : ℕ) (C : Finset (Fin N_full))
    (hSub : N_sub ≤ N_full)
    (choose : (s : Fin S) → (avail : Finset (Fin N_full)) → (k : ℕ) →
      k ≤ avail.card → Finset (Fin N_full)) (s : Fin S) :
    (algGenSubnetWith N_full S N_sub C hSub choose s).Pairwise (· < ·) := by
  rw [algGenSubnetWith_def]; exact (Finset.sortedLT_sort _).pairwise

/-- Under the feasibility assumptions and valid padding axioms, every subnet returned by
`algGenSubnetWith` has exact length `N_sub`. -/
theorem algGenSubnetWith_length {N_full S N_sub : ℕ} (C : Finset (Fin N_full)) (hS : 0 < S)
    (hSub : N_sub ≤ N_full) (hBound : N_full + (S - 1) * C.card ≤ S * N_sub)
    (choose : (s : Fin S) → (avail : Finset (Fin N_full)) → (k : ℕ) →
      k ≤ avail.card → Finset (Fin N_full))
    (hchoose_sub : ∀ s avail k hk, choose s avail k hk ⊆ avail)
    (hchoose_card : ∀ s avail k hk, (choose s avail k hk).card = k) (s : Fin S) :
    (algGenSubnetWith N_full S N_sub C hSub choose s).length = N_sub := by
  rw [algGenSubnetWith_def, Finset.length_sort]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hpad ↦
    (Finset.mem_sdiff.mp (hchoose_sub _ _ _ _ hpad)).2 hx), hchoose_card]
  have hle := card_algRoundRobinBlocks_le C hS hBound s; omega

/-- Under the feasibility assumptions and valid padding axioms, the sets underlying
`algGenSubnetWith` form a valid subnet blueprint. -/
theorem algGenSubnetWith_isValidSubnetBlueprint {N_full S N_sub : ℕ} (C : Finset (Fin N_full))
    (hS : 0 < S) (hSub : N_sub ≤ N_full) (hBound : N_full + (S - 1) * C.card ≤ S * N_sub)
    (choose : (s : Fin S) → (avail : Finset (Fin N_full)) → (k : ℕ) →
      k ≤ avail.card → Finset (Fin N_full))
    (hchoose_sub : ∀ s avail k hk, choose s avail k hk ⊆ avail)
    (hchoose_card : ∀ s avail k hk, (choose s avail k hk).card = k) :
    isValidSubnetBlueprint N_full S N_sub C
      (fun s ↦ (algGenSubnetWith N_full S N_sub C hSub choose s).toFinset) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; dsimp only; rw [algGenSubnetWith_toFinset]
    exact (subset_algRoundRobinBlocks N_full S C s).trans Finset.subset_union_left
  · intro b; obtain ⟨s, hs⟩ := exists_mem_algRoundRobinBlocks C hS b
    refine ⟨s, ?_⟩; dsimp only; rw [algGenSubnetWith_toFinset]; exact Finset.subset_union_left hs
  · intro s; dsimp only
    have hnodup : (algGenSubnetWith N_full S N_sub C hSub choose s).Nodup := by
      rw [algGenSubnetWith_def]; exact Finset.sort_nodup _ _
    rw [List.toFinset_card_of_nodup hnodup]
    exact algGenSubnetWith_length C hS hSub hBound choose hchoose_sub hchoose_card s

/-- Canonical deterministic specialization of Algorithm 1 (`alg:gen_subnet`), padding each subnet
with the smallest `N_empty` blocks `(avail.sort (· ≤ ·)).take k`. -/
def algGenSubnet (N_full S N_sub : ℕ) (C : Finset (Fin N_full)) (hSub : N_sub ≤ N_full) :
    Fin S → List (Fin N_full) :=
  algGenSubnetWith N_full S N_sub C hSub fun _ avail k _ ↦ ((avail.sort (· ≤ ·)).take k).toFinset

lemma algGenSubnet_def (N_full S N_sub : ℕ) (C : Finset (Fin N_full)) (hSub : N_sub ≤ N_full) :
    algGenSubnet N_full S N_sub C hSub =
      algGenSubnetWith N_full S N_sub C hSub fun _ avail k _ ↦
        ((avail.sort (· ≤ ·)).take k).toFinset := by rfl

/-- Each output list of `algGenSubnet` is strictly increasing (`Pairwise (· < ·)`). -/
theorem algGenSubnet_pairwise_lt (N_full S N_sub : ℕ) (C : Finset (Fin N_full))
    (hSub : N_sub ≤ N_full) (s : Fin S) :
    (algGenSubnet N_full S N_sub C hSub s).Pairwise (· < ·) := by
  rw [algGenSubnet_def]; exact algGenSubnetWith_pairwise_lt N_full S N_sub C hSub _ s

private lemma take_sort_toFinset_subset {α : Type*} [LinearOrder α] (avail : Finset α)
    (k : ℕ) : ((avail.sort (· ≤ ·)).take k).toFinset ⊆ avail := fun _ hx ↦
  (Finset.mem_sort (α := α) (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))

private lemma take_sort_toFinset_card {α : Type*} [LinearOrder α] (avail : Finset α)
    {k : ℕ} (hk : k ≤ avail.card) : ((avail.sort (· ≤ ·)).take k).toFinset.card = k := by
  rw [List.toFinset_card_of_nodup (Finset.sort_nodup avail (· ≤ ·)).take,
    List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hk

/-- Every subnet produced by `algGenSubnet` has length `N_sub` under the feasibility bounds. -/
theorem algGenSubnet_length {N_full S N_sub : ℕ} (C : Finset (Fin N_full)) (hS : 0 < S)
    (hSub : N_sub ≤ N_full) (hBound : N_full + (S - 1) * C.card ≤ S * N_sub) (s : Fin S) :
    (algGenSubnet N_full S N_sub C hSub s).length = N_sub := by
  rw [algGenSubnet_def]
  exact algGenSubnetWith_length C hS hSub hBound _
    (fun _ avail k _ ↦ take_sort_toFinset_subset avail k)
    (fun _ avail _ hk ↦ take_sort_toFinset_card avail hk) s

/-- The sets produced by `algGenSubnet` form a valid subnet blueprint whenever the feasibility
bounds hold. -/
theorem algGenSubnet_isValidSubnetBlueprint {N_full S N_sub : ℕ} (C : Finset (Fin N_full))
    (hS : 0 < S) (hSub : N_sub ≤ N_full) (hBound : N_full + (S - 1) * C.card ≤ S * N_sub) :
    isValidSubnetBlueprint N_full S N_sub C
      (fun s ↦ (algGenSubnet N_full S N_sub C hSub s).toFinset) := by
  rw [algGenSubnet_def]
  exact algGenSubnetWith_isValidSubnetBlueprint C hS hSub hBound _
    (fun _ avail k _ ↦ take_sort_toFinset_subset avail k)
    (fun _ avail _ hk ↦ take_sort_toFinset_card avail hk)

/-- Exact feasibility characterization for valid subnet blueprints (`submission.tex:298-301`):
for `0 < S`, a valid blueprint exists iff `N_sub ≤ N_full` and
`N_full + (S - 1) * C.card ≤ S * N_sub`. -/
theorem exists_validSubnetBlueprint_iff {N_full S N_sub : ℕ} (hS : 0 < S)
    (C : Finset (Fin N_full)) :
    (∃ A : Fin S → Finset (Fin N_full), isValidSubnetBlueprint N_full S N_sub C A) ↔
      N_sub ≤ N_full ∧ N_full + (S - 1) * C.card ≤ S * N_sub := by
  constructor
  · rintro ⟨A, hA⟩
    have hbounds := validSubnetBlueprint_size_bounds hS hA
    exact ⟨hbounds.1, hbounds.2.2.2.1⟩
  · rintro ⟨hSub, hBound⟩
    exact ⟨fun s ↦ (algGenSubnet N_full S N_sub C hSub s).toFinset,
      algGenSubnet_isValidSubnetBlueprint C hS hSub hBound⟩

end SubnetBlueprint

/-! ### Aggregator (`submission.tex:329-333`) and Masked TwIST (`submission.tex:380-390`) -/

section AggregatorAndMasking

/-- TwIST server parameter aggregator (`submission.tex:329-333`, `fig:twist_system`):
`(∑ s, param s * 1_{active s}) / (∑ s, 1_{active s})`. -/
noncomputable def twistAggregateParam {S : ℕ} (active : Fin S → Bool) (param : Fin S → ℝ) : ℝ :=
  (∑ s : Fin S, param s * (if active s then (1 : ℝ) else 0)) /
    (∑ s : Fin S, if active s then (1 : ℝ) else 0)

lemma twistAggregateParam_def {S : ℕ} (active : Fin S → Bool) (param : Fin S → ℝ) :
    twistAggregateParam active param =
      (∑ s : Fin S, param s * (if active s then (1 : ℝ) else 0)) /
        (∑ s : Fin S, if active s then (1 : ℝ) else 0) := by rfl

/-- If at least one worker holds a parameter and all active workers agree on `p`, then
`twistAggregateParam` returns `p` (shared-parameter consistency in `submission.tex:329-333`). -/
theorem twistAggregateParam_const {S : ℕ} (active : Fin S → Bool) (param : Fin S → ℝ) (p : ℝ)
    (hact : ∃ s, active s = true) (hconst : ∀ s, active s = true → param s = p) :
    twistAggregateParam active param = p := by
  obtain ⟨s₀, hs₀⟩ := hact
  have hden_pos : 0 < ∑ s : Fin S, if active s then (1 : ℝ) else 0 := by
    refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, by simp [hs₀]⟩
    split_ifs <;> norm_num
  have hnum : (∑ s : Fin S, param s * (if active s then (1 : ℝ) else 0)) =
      p * ∑ s : Fin S, if active s then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : active s = true
    · simp [hs, hconst s hs]
    · simp [Bool.eq_false_iff.mpr hs]
  rw [twistAggregateParam_def, hnum, mul_div_cancel_right₀ p hden_pos.ne']

/-- If a unique worker `s₀` holds a partitioned parameter, `twistAggregateParam` copies `param s₀`
without collision (`submission.tex:329-330`). -/
theorem twistAggregateParam_unique {S : ℕ} (active : Fin S → Bool) (param : Fin S → ℝ)
    (s₀ : Fin S) (hs₀ : active s₀ = true) (huniq : ∀ s, active s = true → s = s₀) :
    twistAggregateParam active param = param s₀ :=
  twistAggregateParam_const active param (param s₀) ⟨s₀, hs₀⟩ fun s hs ↦ by rw [huniq s hs]

/-- Masked TwIST evaluation of a feed-forward sublayer (`submission.tex:380-390`), zeroing out
hidden neuron activations outside `Set.range ι`. -/
def maskedFFNOutput {d_model d_inner d_inner' : ℕ} (F : FeedForwardSublayer d_model d_inner)
    (ι : Fin d_inner' ↪ Fin d_inner) (act : ℝ → ℝ) (x : Fin d_model → ℝ) : Fin d_model → ℝ :=
  F.fc2.eval (fun j ↦ if j ∈ Finset.univ.map ι then act (F.fc1.eval x j) else 0)

lemma maskedFFNOutput_def {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (act : ℝ → ℝ) (x : Fin d_model → ℝ) :
    maskedFFNOutput F ι act x =
      F.fc2.eval (fun j ↦ if j ∈ Finset.univ.map ι then act (F.fc1.eval x j) else 0) := by rfl

@[simp, grind =]
lemma maskedFFNOutput_apply {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (act : ℝ → ℝ) (x : Fin d_model → ℝ) (i : Fin d_model) :
    maskedFFNOutput F ι act x i =
      F.fc2.eval (fun j ↦ if j ∈ Finset.univ.map ι then act (F.fc1.eval x j) else 0) i := by
  rfl

/-- Masked TwIST evaluation of a feed-forward sublayer when masking pre-activation hidden outputs
of `F.fc1` before applying `act`. -/
def maskedFFNPreActOutput {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (act : ℝ → ℝ) (x : Fin d_model → ℝ) : Fin d_model → ℝ :=
  F.fc2.eval (multidimAct act (fun j ↦ if j ∈ Finset.univ.map ι then F.fc1.eval x j else 0))

lemma maskedFFNPreActOutput_def {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (act : ℝ → ℝ) (x : Fin d_model → ℝ) :
    maskedFFNPreActOutput F ι act x =
      F.fc2.eval (multidimAct act
        (fun j ↦ if j ∈ Finset.univ.map ι then F.fc1.eval x j else 0)) := by rfl

/-- Functional equivalence between Masked TwIST and True TwIST (`ffnSubnet`) for feed-forward
layers (`submission.tex:380-390`). -/
theorem maskedFFNOutput_eq_ffnSubnet {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (act : ℝ → ℝ) (x : Fin d_model → ℝ) :
    maskedFFNOutput F ι act x = (ffnSubnet F ι).eval act x := by
  ext i
  rw [maskedFFNOutput_apply, FeedForwardSublayer.eval_apply,
    AffineLayer.eval_apply, AffineLayer.eval_apply, ffnSubnet_fc2_bias]
  congr 1
  simp only [Matrix.mulVec, dotProduct, ffnSubnet_fc2_weight]
  have hrew : (∑ j : Fin d_inner, F.fc2.weight i j *
        (if j ∈ Finset.univ.map ι then act (F.fc1.eval x j) else 0)) =
      ∑ j : Fin d_inner,
        if j ∈ Finset.univ.map ι then F.fc2.weight i j * act (F.fc1.eval x j) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  have hfc1 : (ffnSubnet F ι).fc1.eval x j' = F.fc1.eval x (ι j') := by
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ffnSubnet_fc1_weight,
      ffnSubnet_fc1_bias]
  rw [multidimAct_apply, hfc1]

/-- Functional equivalence between pre-activation Masked TwIST and True TwIST (`ffnSubnet`) when
`act 0 = 0` (such as `NeuralNetwork.relu`). -/
theorem maskedFFNPreActOutput_eq_ffnSubnet {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    {act : ℝ → ℝ} (hact : act 0 = 0) (x : Fin d_model → ℝ) :
    maskedFFNPreActOutput F ι act x = (ffnSubnet F ι).eval act x := by
  have hmask :
      multidimAct act (fun j ↦ if j ∈ Finset.univ.map ι then F.fc1.eval x j else 0) =
        fun j ↦ if j ∈ Finset.univ.map ι then act (F.fc1.eval x j) else 0 := by
    ext j; rw [multidimAct_apply]; split_ifs <;> simp [hact]
  rw [maskedFFNPreActOutput_def, hmask]
  exact maskedFFNOutput_eq_ffnSubnet F ι act x

/-- Pre-activation Masked TwIST equivalence specialized to `NeuralNetwork.relu`. -/
theorem maskedFFNPreActOutput_relu_eq_ffnSubnet {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (x : Fin d_model → ℝ) :
    maskedFFNPreActOutput F ι NeuralNetwork.relu x =
      (ffnSubnet F ι).eval NeuralNetwork.relu x :=
  maskedFFNPreActOutput_eq_ffnSubnet F ι NeuralNetwork.relu_zero x

/-- Masked TwIST evaluation of multi-head attention (`submission.tex:380-390`), zeroing out head
outputs whose head index lies outside `Set.range ι`. -/
noncomputable def maskedMHAOutput {H H' d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H)
    (allowed : Fin m → Finset (Fin n)) (Xq : Fin m → Fin d_model → ℝ)
    (Xkv : Fin n → Fin d_model → ℝ) : Fin m → Fin d_model → ℝ :=
  fun i ↦ M.wo.eval (fun r ↦
    if (finProdFinEquiv.symm r).1 ∈ Finset.univ.map ι then
      M.concatHeads allowed Xq Xkv i r
    else 0)

lemma maskedMHAOutput_def {H H' d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H)
    (allowed : Fin m → Finset (Fin n)) (Xq : Fin m → Fin d_model → ℝ)
    (Xkv : Fin n → Fin d_model → ℝ) :
    maskedMHAOutput M ι allowed Xq Xkv =
      fun i ↦ M.wo.eval (fun r ↦
        if (finProdFinEquiv.symm r).1 ∈ Finset.univ.map ι then
          M.concatHeads allowed Xq Xkv i r
        else 0) := by rfl

@[simp, grind =]
lemma maskedMHAOutput_apply {H H' d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H)
    (allowed : Fin m → Finset (Fin n)) (Xq : Fin m → Fin d_model → ℝ)
    (Xkv : Fin n → Fin d_model → ℝ) (i : Fin m) (a : Fin d_model) :
    maskedMHAOutput M ι allowed Xq Xkv i a =
      M.wo.eval (fun r ↦
        if (finProdFinEquiv.symm r).1 ∈ Finset.univ.map ι then
          M.concatHeads allowed Xq Xkv i r
        else 0) a := by rfl

/-- Functional equivalence between Masked TwIST (`head_mask`) and True TwIST (`mhaSubnet`) for
multi-head attention layers (`submission.tex:380-390`). -/
theorem maskedMHAOutput_eq_mhaSubnet {H H' d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H)
    (allowed : Fin m → Finset (Fin n)) (Xq : Fin m → Fin d_model → ℝ)
    (Xkv : Fin n → Fin d_model → ℝ) :
    maskedMHAOutput M ι allowed Xq Xkv = (mhaSubnet M ι).eval allowed Xq Xkv := by
  ext i a
  rw [maskedMHAOutput_apply, MultiHeadAttention.eval_apply]
  simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, mhaSubnet_wo_bias]
  congr 1
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hlhs :
      (∑ h : Fin H, ∑ k : Fin d_v, M.wo.weight a (finProdFinEquiv (h, k)) *
        (if (finProdFinEquiv.symm (finProdFinEquiv (h, k))).1 ∈ Finset.univ.map ι then
          M.concatHeads allowed Xq Xkv i (finProdFinEquiv (h, k)) else 0)) =
      ∑ h : Fin H, if h ∈ Finset.univ.map ι then
        ∑ k : Fin d_v,
          M.wo.weight a (finProdFinEquiv (h, k)) * (M.heads h).eval allowed Xq Xkv i k
      else 0 := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Equiv.symm_apply_apply, MultiHeadAttention.concatHeads_finProdFinEquiv]
    split_ifs <;> simp
  rw [hlhs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]
  refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mhaSubnet_wo_weight, Equiv.symm_apply_apply, mhaSubnet_heads,
    MultiHeadAttention.concatHeads_finProdFinEquiv]

/-- Connecting Algorithm 1 (`isValidSubnetBlueprint`) to the Aggregator (`submission.tex:329-333`):
every block `b` in a valid blueprint is assigned to at least one worker, so shared-parameter
aggregation never divides by zero and recovers `p`. -/
theorem twistAggregateParam_const_of_isValidSubnetBlueprint {N_full S N_sub : ℕ}
    {C : Finset (Fin N_full)} {A : Fin S → Finset (Fin N_full)}
    (hA : isValidSubnetBlueprint N_full S N_sub C A) (b : Fin N_full) (param : Fin S → ℝ)
    (p : ℝ) (hconst : ∀ s, b ∈ A s → param s = p) :
    twistAggregateParam (fun s ↦ decide (b ∈ A s)) param = p := by
  obtain ⟨s₀, hs₀⟩ := hA.2.1 b
  exact twistAggregateParam_const _ param p ⟨s₀, decide_eq_true hs₀⟩
    fun s hs ↦ hconst s (of_decide_eq_true hs)

/-- If a block `b` in a valid blueprint is assigned to a unique worker `s₀`, the Aggregator
copies `param s₀` directly without collision (`submission.tex:329-330`). -/
theorem twistAggregateParam_unique_of_isValidSubnetBlueprint {N_full S N_sub : ℕ}
    {C : Finset (Fin N_full)} {A : Fin S → Finset (Fin N_full)}
    (hA : isValidSubnetBlueprint N_full S N_sub C A) (b : Fin N_full) (param : Fin S → ℝ)
    (s₀ : Fin S) (huniq : ∀ s, b ∈ A s → s = s₀) :
    twistAggregateParam (fun s ↦ decide (b ∈ A s)) param = param s₀ := by
  obtain ⟨s₁, hs₁⟩ := hA.2.1 b
  have hs₀ : b ∈ A s₀ := huniq s₁ hs₁ ▸ hs₁
  exact twistAggregateParam_unique _ param s₀ (decide_eq_true hs₀)
    fun s hs ↦ huniq s (of_decide_eq_true hs)

/-- Full Pre-LN Transformer layer equivalence between physical True TwIST subnetworks
(`mhaSubnet` + `ffnSubnet`) and Masked TwIST (`maskedMHAOutput` + `maskedFFNOutput`). -/
theorem PreLNTransformerLayer.eval_subnet_eq_masked
    {H H' d_model d_head d_inner d_inner' m : ℕ}
    (L : PreLNTransformerLayer H d_model d_head d_inner)
    (ι_attn : Fin H' ↪ Fin H) (ι_ffn : Fin d_inner' ↪ Fin d_inner)
    (act : ℝ → ℝ) (eps : ℝ) (X : Fin m → Fin d_model → ℝ) :
    let L' : PreLNTransformerLayer H' d_model d_head d_inner' :=
      { normAttn := L.normAttn
        selfAttn := mhaSubnet L.selfAttn ι_attn
        normFfn := L.normFfn
        ffn := ffnSubnet L.ffn ι_ffn }
    let Xattnln := fun i ↦ L.normAttn.eval eps (X i)
    let Yattn := fun i ↦ X i + maskedMHAOutput L.selfAttn ι_attn (fullMask m m) Xattnln Xattnln i
    L'.eval act eps X = fun i ↦
      Yattn i + maskedFFNOutput L.ffn ι_ffn act (L.normFfn.eval eps (Yattn i)) := by
  intro L' Xattnln Yattn
  ext i k
  have hattn : L'.attnResidual eps X = Yattn := by
    ext r c
    rw [PreLNTransformerLayer.attnResidual_apply]
    dsimp only [L', Yattn, Xattnln]
    rw [maskedMHAOutput_eq_mhaSubnet]
  rw [PreLNTransformerLayer.eval_apply, hattn]
  dsimp only [L']
  rw [maskedFFNOutput_eq_ffnSubnet]

end AggregatorAndMasking

/-! ### Memory, Parameter Counts, and Communication (`sec:memory_and_communication`) -/

section MemoryAndCommunication

/-- Token embedding parameter count `N_embd = N_vocab * d_model` (`submission.tex:1000`). -/
def embdParamCount (N_vocab d_model : ℕ) : ℕ := N_vocab * d_model
lemma embdParamCount_def (N_vocab d_model : ℕ) :
    embdParamCount N_vocab d_model = N_vocab * d_model := by rfl

/-- Attention layer parameter count `N_attn = 4 * d_attn * d_model + 3 * d_attn + d_model`
(`submission.tex:1000`). -/
def attnLayerParamCount (d_attn d_model : ℕ) : ℕ :=
  4 * d_attn * d_model + 3 * d_attn + d_model
lemma attnLayerParamCount_def (d_attn d_model : ℕ) :
    attnLayerParamCount d_attn d_model = 4 * d_attn * d_model + 3 * d_attn + d_model := by rfl

/-- Feed-forward layer parameter count `N_ffn = 2 * d_ffn * d_model + d_ffn + d_model`
(`submission.tex:1000`). -/
def ffnLayerParamCount (d_ffn d_model : ℕ) : ℕ :=
  2 * d_ffn * d_model + d_ffn + d_model
lemma ffnLayerParamCount_def (d_ffn d_model : ℕ) :
    ffnLayerParamCount d_ffn d_model = 2 * d_ffn * d_model + d_ffn + d_model := by rfl

/-- Layer normalization parameter count `N_ln = 2 * d_model` (`submission.tex:1000`). -/
def layerNormParamCount (d_model : ℕ) : ℕ := 2 * d_model
lemma layerNormParamCount_def (d_model : ℕ) : layerNormParamCount d_model = 2 * d_model := by rfl

/-- Exact parameter count of a physical transformer layer with attention width `d_attn` and
feed-forward hidden dimension `d_ffn`. -/
def transformerLayerParamCount (d_model d_attn d_ffn : ℕ) : ℕ :=
  layerNormParamCount d_model + attnLayerParamCount d_attn d_model +
    ffnLayerParamCount d_ffn d_model
lemma transformerLayerParamCount_def (d_model d_attn d_ffn : ℕ) :
    transformerLayerParamCount d_model d_attn d_ffn =
      layerNormParamCount d_model + attnLayerParamCount d_attn d_model +
        ffnLayerParamCount d_ffn d_model := by rfl

/-- Real-valued sparsity-weighted layer parameter count
`N_layer^l = N_ln + α_l * N_attn + β_l * N_ffn` (`submission.tex:1000`). -/
def transformerLayerParamCountReal (d_model d_attn d_ffn : ℕ) (α β : ℝ) : ℝ :=
  (layerNormParamCount d_model : ℝ) + α * (attnLayerParamCount d_attn d_model : ℝ) +
    β * (ffnLayerParamCount d_ffn d_model : ℝ)
lemma transformerLayerParamCountReal_def (d_model d_attn d_ffn : ℕ) (α β : ℝ) :
    transformerLayerParamCountReal d_model d_attn d_ffn α β =
      (layerNormParamCount d_model : ℝ) + α * (attnLayerParamCount d_attn d_model : ℝ) +
        β * (ffnLayerParamCount d_ffn d_model : ℝ) := by rfl

/-- Total parameter count `N_model = N_embd + ∑ l, N_layer^l + N_proj`
(`submission.tex:1001-1004`). -/
def transformerModelParamCount (L N_vocab d_model : ℕ) (d_attn d_ffn : Fin L → ℕ)
    (N_proj : ℕ) : ℕ :=
  embdParamCount N_vocab d_model +
    (∑ l : Fin L, transformerLayerParamCount d_model (d_attn l) (d_ffn l)) + N_proj
lemma transformerModelParamCount_def (L N_vocab d_model : ℕ) (d_attn d_ffn : Fin L → ℕ)
    (N_proj : ℕ) :
    transformerModelParamCount L N_vocab d_model d_attn d_ffn N_proj =
      embdParamCount N_vocab d_model +
        (∑ l : Fin L, transformerLayerParamCount d_model (d_attn l) (d_ffn l)) + N_proj := by
  rfl

/-- Real-valued sparsity-weighted total parameter count (`submission.tex:1000-1004`). -/
def transformerModelParamCountReal (L N_vocab d_model d_attn d_ffn N_proj : ℕ)
    (α β : Fin L → ℝ) : ℝ :=
  (embdParamCount N_vocab d_model : ℝ) +
    (∑ l : Fin L, transformerLayerParamCountReal d_model d_attn d_ffn (α l) (β l)) +
    (N_proj : ℝ)
lemma transformerModelParamCountReal_def (L N_vocab d_model d_attn d_ffn N_proj : ℕ)
    (α β : Fin L → ℝ) :
    transformerModelParamCountReal L N_vocab d_model d_attn d_ffn N_proj α β =
      (embdParamCount N_vocab d_model : ℝ) +
        (∑ l : Fin L, transformerLayerParamCountReal d_model d_attn d_ffn (α l) (β l)) +
        (N_proj : ℝ) := by rfl

/-- The sum of `AffineLayer.paramCount` over all projections in `MultiHeadAttention` equals
`attnLayerParamCount (H * dHead) dModel`. -/
theorem attnLayerParamCount_eq_sum_affine {H dModel dHead : ℕ}
    (M : MultiHeadAttention H dModel dHead dHead) :
    (∑ h : Fin H,
      ((M.heads h).wq.paramCount + (M.heads h).wk.paramCount +
        (M.heads h).wv.paramCount)) + M.wo.paramCount =
      attnLayerParamCount (H * dHead) dModel := by
  simp only [AffineLayer.paramCount_eq, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    attnLayerParamCount_def]
  ring

/-- The sum of `AffineLayer.paramCount` over `F.fc1` and `F.fc2` in `FeedForwardSublayer` equals
`ffnLayerParamCount dFfn dModel`. -/
theorem ffnLayerParamCount_eq_sum_affine {dModel dFfn : ℕ}
    (F : FeedForwardSublayer dModel dFfn) :
    F.fc1.paramCount + F.fc2.paramCount = ffnLayerParamCount dFfn dModel := by
  simp only [AffineLayer.paramCount_eq, ffnLayerParamCount_def]; ring

/-- Monotonicity of `transformerLayerParamCount` in the active attention and FFN widths. -/
theorem transformerLayerParamCount_mono {d_model d_attn₁ d_attn₂ d_ffn₁ d_ffn₂ : ℕ}
    (hattn : d_attn₁ ≤ d_attn₂) (hffn : d_ffn₁ ≤ d_ffn₂) :
    transformerLayerParamCount d_model d_attn₁ d_ffn₁ ≤
      transformerLayerParamCount d_model d_attn₂ d_ffn₂ := by
  simp only [transformerLayerParamCount_def, attnLayerParamCount_def, ffnLayerParamCount_def,
    layerNormParamCount_def]
  gcongr

/-- Monotonicity of `transformerModelParamCount`: every structured subnetwork has at most as many
parameters as the full model. -/
theorem transformerModelParamCount_mono {L N_vocab d_model N_proj : ℕ}
    {d_attn_sub d_attn_full d_ffn_sub d_ffn_full : Fin L → ℕ}
    (hattn : ∀ l, d_attn_sub l ≤ d_attn_full l) (hffn : ∀ l, d_ffn_sub l ≤ d_ffn_full l) :
    transformerModelParamCount L N_vocab d_model d_attn_sub d_ffn_sub N_proj ≤
      transformerModelParamCount L N_vocab d_model d_attn_full d_ffn_full N_proj := by
  simp only [transformerModelParamCount_def]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Finset.sum_le_sum fun l _ ↦
    transformerLayerParamCount_mono (hattn l) (hffn l)) _) _

/-- Monotonicity of `transformerModelParamCountReal` in the per-layer sparsities `α, β`. -/
theorem transformerModelParamCountReal_mono {L N_vocab d_model d_attn d_ffn N_proj : ℕ}
    {α₁ α₂ β₁ β₂ : Fin L → ℝ} (hα : ∀ l, α₁ l ≤ α₂ l) (hβ : ∀ l, β₁ l ≤ β₂ l) :
    transformerModelParamCountReal L N_vocab d_model d_attn d_ffn N_proj α₁ β₁ ≤
      transformerModelParamCountReal L N_vocab d_model d_attn d_ffn N_proj α₂ β₂ := by
  simp only [transformerModelParamCountReal_def, transformerLayerParamCountReal_def]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ ?_)) le_rfl
  have h1 :=
    mul_le_mul_of_nonneg_right (hα l) (Nat.cast_nonneg (attnLayerParamCount d_attn d_model))
  have h2 :=
    mul_le_mul_of_nonneg_right (hβ l) (Nat.cast_nonneg (ffnLayerParamCount d_ffn d_model))
  linarith

/-- Asymptotic memory/parameter ratio bounds (`submission.tex:360-361`): when a model consists of
`N_shared` unpartitioned parameters and `N_part` partitioned parameters scaled by `κ ∈ [0, 1]`,
the parameter ratio `N_sub / N_full` satisfies `κ ≤ N_sub / N_full` and
`N_sub / N_full - κ ≤ N_shared / N_full`. -/
theorem subModelParamRatio_bounds {N_shared N_part κ : ℝ} (hshared : 0 ≤ N_shared)
    (hfull : 0 < N_shared + N_part) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    let N_full := N_shared + N_part
    let N_sub := N_shared + κ * N_part
    κ ≤ N_sub / N_full ∧ N_sub / N_full - κ ≤ N_shared / N_full := by
  intro N_full N_sub
  have hdiff_eq : N_sub / N_full - κ = ((1 - κ) * N_shared) / N_full := by
    dsimp [N_full, N_sub]; field_simp [hfull.ne']; ring
  have hlow : 0 ≤ N_sub / N_full - κ := by
    rw [hdiff_eq]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hκ1) hshared) hfull.le
  have hhigh : N_sub / N_full - κ ≤ N_shared / N_full := by
    rw [hdiff_eq]
    exact div_le_div_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) hshared) (one_mul N_shared).le) hfull.le
  exact ⟨sub_nonneg.mp hlow, hhigh⟩

/-- Specialization of `subModelParamRatio_bounds` to `transformerModelParamCountReal` with
unpartitioned layers `sharedLayers` and partitioned layers scaled uniformly by `κ ∈ [0, 1]`. -/
theorem transformerModelParamCountReal_ratio_bounds
    {L N_vocab d_model d_attn d_ffn N_proj : ℕ} (sharedLayers : Finset (Fin L)) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hfull : 0 < transformerModelParamCountReal L N_vocab d_model d_attn d_ffn N_proj
      (fun _ ↦ 1) (fun _ ↦ 1)) :
    let α := fun l : Fin L ↦ if l ∈ sharedLayers then (1 : ℝ) else κ
    let N_full := transformerModelParamCountReal L N_vocab d_model d_attn d_ffn N_proj
      (fun _ ↦ 1) (fun _ ↦ 1)
    let N_sub := transformerModelParamCountReal L N_vocab d_model d_attn d_ffn N_proj α α
    let N_shared : ℝ := (embdParamCount N_vocab d_model : ℝ) +
      (L : ℝ) * (layerNormParamCount d_model : ℝ) +
      (sharedLayers.card : ℝ) *
        ((attnLayerParamCount d_attn d_model : ℝ) + (ffnLayerParamCount d_ffn d_model : ℝ)) +
      (N_proj : ℝ)
    κ ≤ N_sub / N_full ∧ N_sub / N_full - κ ≤ N_shared / N_full := by
  intro α N_full N_sub N_shared
  let block : ℝ :=
    (attnLayerParamCount d_attn d_model : ℝ) + (ffnLayerParamCount d_ffn d_model : ℝ)
  let N_part : ℝ := ((L - sharedLayers.card : ℕ) : ℝ) * block
  have hshared_nonneg : 0 ≤ N_shared := by positivity
  have hcard_sdiff : (Finset.univ \ sharedLayers).card = L - sharedLayers.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ sharedLayers)
    simp only [Finset.card_univ, Fintype.card_fin] at h; omega
  have hsum_split : ∀ c : ℝ,
      (∑ l : Fin L, transformerLayerParamCountReal d_model d_attn d_ffn
        (if l ∈ sharedLayers then (1 : ℝ) else c)
        (if l ∈ sharedLayers then (1 : ℝ) else c)) =
      (L : ℝ) * (layerNormParamCount d_model : ℝ) +
        (sharedLayers.card : ℝ) * block + c * N_part := by
    intro c
    have hterm : ∀ l : Fin L, transformerLayerParamCountReal d_model d_attn d_ffn
        (if l ∈ sharedLayers then (1 : ℝ) else c)
        (if l ∈ sharedLayers then (1 : ℝ) else c) =
        (layerNormParamCount d_model : ℝ) +
          (if l ∈ sharedLayers then block else c * block) := fun l ↦ by
      rw [transformerLayerParamCountReal_def]; split_ifs <;> simp only [block] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_sdiff (Finset.subset_univ sharedLayers)]
    have hs1 : ∑ l ∈ Finset.univ \ sharedLayers, (if l ∈ sharedLayers then block else c * block) =
        c * N_part := by
      rw [Finset.sum_congr rfl fun l hl ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hl).2,
        Finset.sum_const, hcard_sdiff, nsmul_eq_mul]
      dsimp only [N_part]; ring
    have hs2 : ∑ l ∈ sharedLayers, (if l ∈ sharedLayers then block else c * block) =
        (sharedLayers.card : ℝ) * block := by
      rw [Finset.sum_congr rfl fun _ hl ↦ ite_eq_left_iff.mpr fun h ↦ absurd hl h,
        Finset.sum_const, nsmul_eq_mul]
    rw [hs1, hs2]; ring
  have hfull_eq : N_full = N_shared + N_part := by
    have h1 : (∑ l : Fin L, transformerLayerParamCountReal d_model d_attn d_ffn 1 1) =
        (L : ℝ) * (layerNormParamCount d_model : ℝ) +
          (sharedLayers.card : ℝ) * block + 1 * N_part := by simpa using hsum_split 1
    dsimp only [N_full]; rw [transformerModelParamCountReal_def, h1]; dsimp only [N_shared]; ring
  have hsub_eq : N_sub = N_shared + κ * N_part := by
    dsimp only [N_sub, α]; rw [transformerModelParamCountReal_def, hsum_split κ]
    dsimp only [N_shared]; ring
  change 0 < N_full at hfull; rw [hfull_eq] at hfull
  have hbounds := subModelParamRatio_bounds hshared_nonneg hfull hκ0 hκ1
  dsimp only at hbounds; rwa [← hfull_eq, ← hsub_eq] at hbounds

/-- Approximate Adam training memory in bytes: `4 * bytesPerParam * nParams`
(`submission.tex:1006`). -/
def adamTrainMemoryBytes (nParams bytesPerParam : ℕ) : ℕ := 4 * bytesPerParam * nParams
lemma adamTrainMemoryBytes_def (nParams bytesPerParam : ℕ) :
    adamTrainMemoryBytes nParams bytesPerParam = 4 * bytesPerParam * nParams := by rfl

/-- Subnetworks require at most as much Adam training memory as the full model. -/
theorem adamTrainMemoryBytes_mono {nSub nFull : ℕ} (h : nSub ≤ nFull) (bytesPerParam : ℕ) :
    adamTrainMemoryBytes nSub bytesPerParam ≤ adamTrainMemoryBytes nFull bytesPerParam :=
  Nat.mul_le_mul_left _ h

/-- Training memory bound specialized to `transformerModelParamCount`. -/
theorem adamTrainMemoryBytes_transformerModel_le {L N_vocab d_model N_proj : ℕ}
    {d_attn_sub d_attn_full d_ffn_sub d_ffn_full : Fin L → ℕ}
    (hattn : ∀ l, d_attn_sub l ≤ d_attn_full l) (hffn : ∀ l, d_ffn_sub l ≤ d_ffn_full l)
    (bytesPerParam : ℕ) :
    adamTrainMemoryBytes
      (transformerModelParamCount L N_vocab d_model d_attn_sub d_ffn_sub N_proj) bytesPerParam ≤
      adamTrainMemoryBytes
        (transformerModelParamCount L N_vocab d_model d_attn_full d_ffn_full N_proj)
        bytesPerParam :=
  adamTrainMemoryBytes_mono (transformerModelParamCount_mono hattn hffn) bytesPerParam

/-- Per-round bidirectional communication volume in bytes across `nWorkers` workers:
`2 * nWorkers * bytesPerParam * nParams` (`submission.tex:1006`). -/
def roundCommBytes (nWorkers nParams bytesPerParam : ℕ) : ℕ :=
  2 * nWorkers * bytesPerParam * nParams
lemma roundCommBytes_def (nWorkers nParams bytesPerParam : ℕ) :
    roundCommBytes nWorkers nParams bytesPerParam =
      2 * nWorkers * bytesPerParam * nParams := by rfl

/-- Subnetworks incur at most as much per-round communication volume as the full model. -/
theorem roundCommBytes_mono {nSub nFull : ℕ} (h : nSub ≤ nFull) (nWorkers bytesPerParam : ℕ) :
    roundCommBytes nWorkers nSub bytesPerParam ≤ roundCommBytes nWorkers nFull bytesPerParam :=
  Nat.mul_le_mul_left _ h

/-- Communication volume bound specialized to `transformerModelParamCount`. -/
theorem roundCommBytes_transformerModel_le {L N_vocab d_model N_proj : ℕ}
    {d_attn_sub d_attn_full d_ffn_sub d_ffn_full : Fin L → ℕ}
    (hattn : ∀ l, d_attn_sub l ≤ d_attn_full l) (hffn : ∀ l, d_ffn_sub l ≤ d_ffn_full l)
    (nWorkers bytesPerParam : ℕ) :
    roundCommBytes nWorkers
      (transformerModelParamCount L N_vocab d_model d_attn_sub d_ffn_sub N_proj) bytesPerParam ≤
      roundCommBytes nWorkers
        (transformerModelParamCount L N_vocab d_model d_attn_full d_ffn_full N_proj)
        bytesPerParam :=
  roundCommBytes_mono (transformerModelParamCount_mono hattn hffn) nWorkers bytesPerParam

end MemoryAndCommunication

end Papers.arxiv_2511_03983
