module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Wakiyama, Tomohiro I, Hiroshi
   Sakamoto, "Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic
   Encryption", arXiv:2505.12869, https://arxiv.org/abs/2505.12869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12869.ImprovedPCwc
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.DepthParameters.Scheme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 (Improved pCWC): Circuit Complexity, Space Bounds, and Theorem 2 on FHE

Boolean circuit synthesis (`O(k n log³ n)` gates), working-memory space bounds (`O(kn)` words and
`O(k n log n)` bits), single-round FHE execution (`Theorem 2`, `main.tex:461-509`),
and intended-domain joint non-vacuity witness using lattice-based GSW FHE for Koki Wakiyama,
Tomohiro I, and Hiroshi Sakamoto (`arXiv:2505.12869`).

## Main definitions

- `Papers.arxiv_2505_12869.improvedStateWires`: circuit wire set for `ImprovedState d k`.
- `Papers.arxiv_2505_12869.improvedPCwcWordSpace`,
  `Papers.arxiv_2505_12869.improvedPCwcBitSpace`: working-memory accounting for `(D, F, C)`,
  `L[1..k][1..N]`, `PostL`, `MapL`, `MapL⁻¹`, `f_t`, and `b`.

## Main results

- `Papers.arxiv_2505_12869.exists_improvedPCwc_circuit`: existence of a De Morgan Boolean
  circuit computing Algorithm 3 with at most `81 * k * 2 ^ d * (d + 1) ^ 3` gates.
- `Papers.arxiv_2505_12869.exists_improvedPCwc_circuit_of_size`: `O(k n log³ n)` gate bound
  (`≤ 1296 * k * n * (Nat.log 2 n + 1) ^ 3`) on padded `n`-sample datasets.
- `Papers.arxiv_2505_12869.improvedPCwcWordSpace_le`,
  `Papers.arxiv_2505_12869.improvedPCwcBitSpace_le`: `O(kn)` word-space and `O(k n log n)`
  bit-space bounds.
- `Papers.arxiv_2505_12869.theorem2_improvedPCwc_fhe`: full Theorem 2 over any correct,
  fixed-width, bootstrappable FHE scheme via `Cslib.Crypto.Homomorphic.FixedKey.evaluateCircuit`.
- `Papers.arxiv_2505_12869.theorems_joint_nonvacuity`: joint non-vacuity witness instantiating
  Theorems 1 and 2 with lattice-based GSW FHE on the 8-sample, 5-feature Table 2 dataset.
-/

public section

namespace Papers.arxiv_2505_12869

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Iteration
open Cslib.Crypto.Homomorphic

/-! ### Wire Sets and Phase 1 Prefix-Equality Synthesis -/

/-- Wire set of an `ImprovedState d k` function on `BitString inp`. -/
@[expose] def improvedStateWires {inp d k : ℕ} (st : BitString inp → ImprovedState d k) :
    Set (BooleanFunction inp) :=
  (Set.range fun p x => (st x).prevFeat p) ∪
    (wordArrayWires fun x => (st x).postL) ∪
    (Set.range fun p x => (st x).cls p) ∪
    (wordArrayWires fun x => (st x).mapL) ∪
    (Set.range fun j x => (st x).bits j)

/-- Synthesizing `initPrefixEq` for all `j ≤ m` incrementally in `m * (7 * 2 ^ d)` gates. -/
private theorem synthesis_initPrefixEq {inp d k : ℕ} (s : Set (BooleanFunction inp))
    (rows : BitString inp → Fin (BitonicSort.arity d) → Row k)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hrows : ∀ p j, (fun x => (rows x p).features j) ∈ s) (m : ℕ) (hm : m ≤ k) :
    Synthesis interpretation s
      (⋃ (j : Fin (m + 1)), Set.range fun p x => initPrefixEq (rows x) j.val p)
      (m * (7 * 2 ^ d)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    refine Synthesis.of_subset ?_
    rintro _ hfn
    obtain ⟨j, p, rfl⟩ := Set.mem_iUnion.mp hfn
    have hj0 : j.val = 0 := by omega
    simpa only [hj0, initPrefixEq_zero] using htrue
  | succ m ih =>
    have hprev := ih (by omega)
    let s₁ := s ∪ ⋃ (j : Fin (m + 1)), Set.range fun p x => initPrefixEq (rows x) j.val p
    have hm' : m < k := by omega
    have hstep : Synthesis interpretation s₁
        (Set.range fun p x => initPrefixEq (rows x) (m + 1) p) (7 * 2 ^ d) := by
      have hfam := Synthesis.family (I := interpretation) (s := s₁)
        (fun p x => initPrefixEq (rows x) (m + 1) p) (fun _ => 7) fun p => by
          by_cases hp : 0 < p.val
          · have hprev_p : (fun x => initPrefixEq (rows x) m p) ∈ s₁ :=
              Or.inr (Set.mem_iUnion.mpr ⟨⟨m, by omega⟩, ⟨p, rfl⟩⟩)
            have ha : (fun x => (rows x ⟨p.val - 1, by omega⟩).features ⟨m, hm'⟩) ∈ s₁ :=
              Or.inl (hrows _ _)
            have hb : (fun x => (rows x p).features ⟨m, hm'⟩) ∈ s₁ :=
              Or.inl (hrows _ _)
            have heq := synthesis_bool_eq s₁ ha hb
            have hand := (Synthesis.of_mem hprev_p).and heq
            have hfn_eq : (fun x => initPrefixEq (rows x) (m + 1) p) =
                fun x => initPrefixEq (rows x) m p &&
                  decide ((rows x ⟨p.val - 1, by omega⟩).features ⟨m, hm'⟩ =
                    (rows x p).features ⟨m, hm'⟩) := by
              funext x
              exact initPrefixEq_succ_of_pos (rows x) hm' hp
            rw [hfn_eq]
            exact hand.mono Set.Subset.rfl Set.Subset.rfl (by omega)
          · have hp0 : p.val = 0 := by omega
            have hfn_eq : (fun x => initPrefixEq (rows x) (m + 1) p) = fun _ => true := by
              funext x
              exact initPrefixEq_succ_of_zero (rows x) hm' hp0
            rw [hfn_eq]
            exact (Synthesis.of_mem (Or.inl htrue)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
      have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hpow]
      omega
    refine (hprev.comp hstep).mono Set.Subset.rfl ?_ (by ring_nf; omega)
    rintro _ hfn
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hfn
    by_cases hjm : j.val < m + 1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨j.val, hjm⟩, hj⟩)
    · have hjeq : j.val = m + 1 := by omega
      exact Or.inr (hjeq ▸ hj)

/-! ### Factored Synthesis of Lines 5–6, 7a–7b, and 8–9 -/

/-- Synthesizing the adjacent-equality vector `step6SamePost` costs `2 ^ d * (6 * d + 7)` gates. -/
private theorem synthesis_step6SamePost {inp d : ℕ} (s : Set (BooleanFunction inp))
    (feat5 : BitString inp → Fin (BitonicSort.arity d) → Bool)
    (postL5 : BitString inp → Fin (BitonicSort.arity d) → BitVec d)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hfeat5 : ∀ p, (fun x => feat5 x p) ∈ s)
    (hpostL5 : wordArrayWires postL5 ⊆ s) :
    Synthesis interpretation s
      (Set.range fun p x => step6SamePost (feat5 x) (postL5 x) p)
      (2 ^ d * (6 * d + 7)) := by
  have hfam := Synthesis.family (I := interpretation) (s := s)
    (fun p x => step6SamePost (feat5 x) (postL5 x) p) (fun _ => 6 * d + 7) fun p => by
      by_cases hp : 0 < p.val
      · have hf_eq := synthesis_bool_eq s (hfeat5 ⟨p.val - 1, by omega⟩) (hfeat5 p)
        have hp_eq := synthesis_word_eq s
          (fun x => postL5 x ⟨p.val - 1, by omega⟩) (fun x => postL5 x p)
          (fun _ h => hpostL5 (Set.mem_iUnion.mpr ⟨⟨p.val - 1, by omega⟩, h⟩))
          (fun _ h => hpostL5 (Set.mem_iUnion.mpr ⟨p, h⟩))
        have hfn : (fun x => step6SamePost (feat5 x) (postL5 x) p) =
            fun x => decide (feat5 x ⟨p.val - 1, by omega⟩ = feat5 x p) &&
              decide (postL5 x ⟨p.val - 1, by omega⟩ = postL5 x p) :=
          funext fun x => step6SamePost_of_pos (feat5 x) (postL5 x) hp
        rw [hfn]
        exact (hf_eq.and hp_eq).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      · have hp0 : p.val = 0 := by omega
        have hfn : (fun x => step6SamePost (feat5 x) (postL5 x) p) = fun _ => true :=
          funext fun x => step6SamePost_of_zero (feat5 x) (postL5 x) hp0
        rw [hfn]
        exact (Synthesis.of_mem htrue).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hpow] using hfam

/-- Lines 5–6 of Algorithm 3: stable sort `(f_{t+1}, PostL, C, MapL)` and update `PostL` in
`27 * 2 ^ d * (d + 1) ^ 3` gates. -/
private theorem synthesis_step56 {inp d k : ℕ} (s : Set (BooleanFunction inp))
    (st : BitString inp → ImprovedState d k)
    (hfalse : (fun _ : BitString inp => false) ∈ s)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hst : improvedStateWires st ⊆ s) :
    Synthesis interpretation s
      ((wordArrayWires fun x =>
          prefixLabels d (step6SamePost (fun p => unpackStep5Feat (step5Sort (st x) p))
            (fun p => unpackStep5PostL (step5Sort (st x) p)))) ∪
        (Set.range fun p x => unpackStep5Cls (step5Sort (st x) p)) ∪
        (wordArrayWires fun x p => unpackStep5MapL (step5Sort (st x) p)))
      (27 * 2 ^ d * (d + 1) ^ 3) := by
  let b₀ := Synthesis.Builder.start interpretation s
  have hpack5 : arrayWires (fun x => packStep5 (st x)) ⊆ b₀.wires := by
    rintro _ hfn
    obtain ⟨p, bit, rfl⟩ := Set.mem_iUnion.mp hfn
    refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) bit
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) b1
      · dsimp only
        have h : (fun x => packStep5 (st x) p (Fin.castAdd (1 + (d + d)) (Fin.castAdd d i))) =
            fun x => (st x).prevFeat p := funext fun x => packStep5_feat (st x) p i
        rw [h]
        exact hst (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩))))
      · dsimp only
        have h : (fun x => packStep5 (st x) p (Fin.castAdd (1 + (d + d)) (Fin.natAdd 1 i))) =
            fun _ => indexBits p i := funext fun x => packStep5_idx (st x) p i
        rw [h]
        cases indexBits p i
        · exact hfalse
        · exact htrue
    · refine Fin.addCases (fun i => ?_) (fun b3 => ?_) b2
      · dsimp only
        have h : (fun x => packStep5 (st x) p (Fin.natAdd (1 + d) (Fin.castAdd (d + d) i))) =
            fun x => (st x).cls p := funext fun x => packStep5_cls (st x) p i
        rw [h]
        exact hst (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) b3
        · dsimp only
          have h : (fun x => packStep5 (st x) p
              (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.castAdd d i)))) =
              fun x => ((st x).postL p).getLsbD i.val := funext fun x => packStep5_postL (st x) p i
          rw [h]
          exact hst (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨i, rfl⟩⟩)))))
        · dsimp only
          have h : (fun x => packStep5 (st x) p
              (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.natAdd d i)))) =
              fun x => ((st x).mapL p).getLsbD i.val := funext fun x => packStep5_mapL (st x) p i
          rw [h]
          exact hst (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨i, rfl⟩⟩)))
  let b₁ := b₀.add (synthesis_bitonicSort b₀.wires (Fin.castAdd (1 + (d + d))) d
    (fun x => packStep5 (st x)) hpack5)
  let feat5 : BitString inp → Fin (BitonicSort.arity d) → Bool :=
    fun x p => unpackStep5Feat (step5Sort (st x) p)
  let cls5 : BitString inp → Fin (BitonicSort.arity d) → Bool :=
    fun x p => unpackStep5Cls (step5Sort (st x) p)
  let postL5 : BitString inp → Fin (BitonicSort.arity d) → BitVec d :=
    fun x p => unpackStep5PostL (step5Sort (st x) p)
  let mapL5 : BitString inp → Fin (BitonicSort.arity d) → BitVec d :=
    fun x p => unpackStep5MapL (step5Sort (st x) p)
  have hfeat5_mem : ∀ p, (fun x => feat5 x p) ∈ b₁.wires := fun p =>
    Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.castAdd (1 + (d + d)) (Fin.castAdd d 0),
      funext fun _ => rfl⟩⟩)
  have hcls5_mem : ∀ p, (fun x => cls5 x p) ∈ b₁.wires := fun p =>
    Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.natAdd (1 + d) (Fin.castAdd (d + d) 0),
      funext fun _ => rfl⟩⟩)
  have hpostL5_mem : wordArrayWires postL5 ⊆ b₁.wires := by
    rintro _ hfn
    obtain ⟨p, i, rfl⟩ := Set.mem_iUnion.mp hfn
    dsimp only
    have h : (fun x => (postL5 x p).getLsbD i.val) =
        fun x => step5Sort (st x) p (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.castAdd d i))) := by
      funext x; exact BitString.getLsbD_equivBitVec _ i
    rw [h]
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨_, rfl⟩⟩)
  have hmapL5_mem : wordArrayWires mapL5 ⊆ b₁.wires := by
    rintro _ hfn
    obtain ⟨p, i, rfl⟩ := Set.mem_iUnion.mp hfn
    dsimp only
    have h : (fun x => (mapL5 x p).getLsbD i.val) =
        fun x => step5Sort (st x) p (Fin.natAdd (1 + d) (Fin.natAdd 1 (Fin.natAdd d i))) := by
      funext x; exact BitString.getLsbD_equivBitVec _ i
    rw [h]
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨_, rfl⟩⟩)
  let b₂ := b₁.add (synthesis_step6SamePost b₁.wires feat5 postL5
    (Or.inl htrue) hfeat5_mem hpostL5_mem)
  let b₃ := b₂.add (synthesis_prefixLabels b₂.wires d
    (fun x => step6SamePost (feat5 x) (postL5 x))
    (Or.inl (Or.inl hfalse)) (fun p => Or.inr ⟨p, rfl⟩))
  refine b₃.finish ?_ ?_
  · rintro _ ((hpl | hcl) | hml)
    · exact Or.inr hpl
    · obtain ⟨p, rfl⟩ := hcl
      exact Or.inl (Or.inl (hcls5_mem p))
    · exact Or.inl (Or.inl (hmapL5_mem hml))
  · dsimp only [b₃, b₂, b₁, b₀, Synthesis.Builder.add, Synthesis.Builder.start]
    set B := 2 ^ d * (d + 1) ^ 3
    have hd_le_cu : d + 1 ≤ (d + 1) ^ 3 := by
      have : (d + 1) ^ 3 = (d + 1) * (d + 1) ^ 2 := by ring
      have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
      nlinarith
    have hs5 : 2 * d * (d + 1) * 2 ^ d * (1 + d + (1 + d + (1 + (d + d))) + 1) ≤ 8 * B := by
      have h1 : 1 + d + (1 + d + (1 + (d + d))) + 1 = 4 * (d + 1) := by omega
      rw [h1]
      calc
        2 * d * (d + 1) * 2 ^ d * (4 * (d + 1))
            = 8 * 2 ^ d * (d * (d + 1) ^ 2) := by ring
        _ ≤ 8 * 2 ^ d * ((d + 1) * (d + 1) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ d))
        _ = 8 * B := by ring
    have h6a : 2 ^ d * (6 * d + 7) ≤ 7 * B := by
      calc
        2 ^ d * (6 * d + 7) ≤ 2 ^ d * (7 * (d + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 7 * B := by ring
    have h6b : 2 ^ d * (12 * d + 2) ≤ 12 * B := by
      calc
        2 ^ d * (12 * d + 2) ≤ 2 ^ d * (12 * (d + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = 12 * B := by ring
    have hgoal : 27 * 2 ^ d * (d + 1) ^ 3 = 27 * B := by ring
    omega

/-- Lines 7a–7b of Algorithm 3: invert `MapL` and align `(f_t, L[t-1])` via two sorting networks
in `12 * 2 ^ d * (d + 1) ^ 3` gates. -/
private theorem synthesis_step7 {inp d : ℕ} (s : Set (BooleanFunction inp))
    (mapL5 : BitString inp → Fin (BitonicSort.arity d) → BitVec d)
    (origFeat : BitString inp → Fin (BitonicSort.arity d) → Bool)
    (origL : BitString inp → Fin (BitonicSort.arity d) → BitVec d)
    (hfalse : (fun _ : BitString inp => false) ∈ s)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (hmapL5 : wordArrayWires mapL5 ⊆ s)
    (horigFeat : ∀ r, (fun x => origFeat x r) ∈ s)
    (horigL : wordArrayWires origL ⊆ s) :
    Synthesis interpretation s
      ((Set.range fun p x =>
          unpackStep7bFeat
            (step7bSort (fun r => unpackStep7aVal (step7aSort (mapL5 x) r))
              (origFeat x) (origL x) p)) ∪
        (wordArrayWires fun x p =>
          unpackStep7bL
            (step7bSort (fun r => unpackStep7aVal (step7aSort (mapL5 x) r))
              (origFeat x) (origL x) p)))
      (12 * 2 ^ d * (d + 1) ^ 3) := by
  let b₀ := Synthesis.Builder.start interpretation s
  have hpack7a : arrayWires (fun x => packStep7a (mapL5 x)) ⊆ b₀.wires := by
    rintro _ hfn
    obtain ⟨p, bit, rfl⟩ := Set.mem_iUnion.mp hfn
    refine Fin.addCases (fun i => ?_) (fun i => ?_) bit
    · dsimp only
      have h : (fun x => packStep7a (mapL5 x) p (Fin.castAdd d i)) =
          fun x => (mapL5 x p).getLsbD (d - 1 - i.val) :=
        funext fun x => packStep7a_key (mapL5 x) p i
      rw [h]
      exact hmapL5 (Set.mem_iUnion.mpr ⟨p, ⟨⟨d - 1 - i.val, by omega⟩, rfl⟩⟩)
    · dsimp only
      have h : (fun x => packStep7a (mapL5 x) p (Fin.natAdd d i)) =
          fun _ => (BitVec.ofNat d p.val).getLsbD i.val :=
        funext fun x => packStep7a_val (mapL5 x) p i
      rw [h]
      cases (BitVec.ofNat d p.val).getLsbD i.val
      · exact hfalse
      · exact htrue
  let b₁ := b₀.add (synthesis_bitonicSort b₀.wires (Fin.castAdd d) d
    (fun x => packStep7a (mapL5 x)) hpack7a)
  let mapLInv : BitString inp → Fin (BitonicSort.arity d) → BitVec d :=
    fun x r => unpackStep7aVal (step7aSort (mapL5 x) r)
  have hmapLInv_mem : wordArrayWires mapLInv ⊆ b₁.wires := by
    rintro _ hfn
    obtain ⟨r, i, rfl⟩ := Set.mem_iUnion.mp hfn
    dsimp only
    have h : (fun x => (mapLInv x r).getLsbD i.val) =
        fun x => step7aSort (mapL5 x) r (Fin.natAdd d i) := by
      funext x; exact BitString.getLsbD_equivBitVec _ i
    rw [h]
    exact Or.inr (Set.mem_iUnion.mpr ⟨r, ⟨Fin.natAdd d i, rfl⟩⟩)
  have hpack7b : arrayWires (fun x =>
      packStep7b (mapLInv x) (origFeat x) (origL x)) ⊆ b₁.wires := by
    rintro _ hfn
    obtain ⟨r, bit, rfl⟩ := Set.mem_iUnion.mp hfn
    refine Fin.addCases (fun i => ?_) (fun b2 => ?_) bit
    · dsimp only
      have h : (fun x => packStep7b (mapLInv x) (origFeat x) (origL x) r
          (Fin.castAdd (1 + d) i)) = fun x => (mapLInv x r).getLsbD (d - 1 - i.val) :=
        funext fun x => packStep7b_key (mapLInv x) (origFeat x) (origL x) r i
      rw [h]
      exact hmapLInv_mem (Set.mem_iUnion.mpr ⟨r, ⟨⟨d - 1 - i.val, by omega⟩, rfl⟩⟩)
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) b2
      · dsimp only
        have h : (fun x => packStep7b (mapLInv x) (origFeat x) (origL x) r
            (Fin.natAdd d (Fin.castAdd d i))) = fun x => origFeat x r :=
          funext fun x => packStep7b_feat (mapLInv x) (origFeat x) (origL x) r i
        rw [h]
        exact Or.inl (horigFeat r)
      · dsimp only
        have h : (fun x => packStep7b (mapLInv x) (origFeat x) (origL x) r
            (Fin.natAdd d (Fin.natAdd 1 i))) = fun x => (origL x r).getLsbD i.val :=
          funext fun x => packStep7b_L (mapLInv x) (origFeat x) (origL x) r i
        rw [h]
        exact Or.inl (horigL (Set.mem_iUnion.mpr ⟨r, ⟨i, rfl⟩⟩))
  let b₂ := b₁.add (synthesis_bitonicSort b₁.wires (Fin.castAdd (1 + d)) d
    (fun x => packStep7b (mapLInv x) (origFeat x) (origL x)) hpack7b)
  refine b₂.finish ?_ ?_
  · rintro _ (hfeat | hL)
    · obtain ⟨p, rfl⟩ := hfeat
      exact Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.natAdd d (Fin.castAdd d 0),
        funext fun _ => rfl⟩⟩)
    · obtain ⟨p, i, rfl⟩ := Set.mem_iUnion.mp hL
      dsimp only
      have h : (fun x => (unpackStep7bL
          (step7bSort (mapLInv x) (origFeat x) (origL x) p)).getLsbD i.val) =
          fun x => step7bSort (mapLInv x) (origFeat x) (origL x) p
            (Fin.natAdd d (Fin.natAdd 1 i)) := by
        funext x; exact BitString.getLsbD_equivBitVec _ i
      rw [h]
      exact Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.natAdd d (Fin.natAdd 1 i), rfl⟩⟩)
  · dsimp only [b₂, b₁, b₀, Synthesis.Builder.add, Synthesis.Builder.start]
    set B := 2 ^ d * (d + 1) ^ 3
    have hs7a : 2 * d * (d + 1) * 2 ^ d * (d + (d + d) + 1) ≤ 6 * B := by
      calc
        2 * d * (d + 1) * 2 ^ d * (d + (d + d) + 1)
            ≤ 2 * d * (d + 1) * 2 ^ d * (3 * (d + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * 2 ^ d * (d * (d + 1) ^ 2) := by ring
        _ ≤ 6 * 2 ^ d * ((d + 1) * (d + 1) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ d))
        _ = 6 * B := by ring
    have hs7b : 2 * d * (d + 1) * 2 ^ d * (d + (d + (1 + d)) + 1) ≤ 6 * B := by
      calc
        2 * d * (d + 1) * 2 ^ d * (d + (d + (1 + d)) + 1)
            ≤ 2 * d * (d + 1) * 2 ^ d * (3 * (d + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * 2 ^ d * (d * (d + 1) ^ 2) := by ring
        _ ≤ 6 * 2 ^ d * ((d + 1) * (d + 1) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ d))
        _ = 6 * B := by ring
    have hgoal : 12 * 2 ^ d * (d + 1) ^ 3 = 12 * B := by ring
    omega

/-- Lines 8–9 of Algorithm 3: compute `b_t` and mask `f_t ← f_t · b_t` in
`14 * 2 ^ d * (d + 1) ^ 3` gates. -/
private theorem synthesis_step89 {inp d : ℕ} (s : Set (BooleanFunction inp))
    (alignedFeat : BitString inp → Fin (BitonicSort.arity d) → Bool)
    (alignedL postLNew : BitString inp → Fin (BitonicSort.arity d) → BitVec d)
    (cls5 : BitString inp → Fin (BitonicSort.arity d) → Bool)
    (halignedFeat : ∀ p, (fun x => alignedFeat x p) ∈ s)
    (halignedL : wordArrayWires alignedL ⊆ s)
    (hpostLNew : wordArrayWires postLNew ⊆ s)
    (hcls5 : ∀ p, (fun x => cls5 x p) ∈ s) :
    Synthesis interpretation s
      ({fun x => step8ComputeBt (alignedL x) (postLNew x) (cls5 x)} ∪
        (Set.range fun p x =>
          alignedFeat x p && step8ComputeBt (alignedL x) (postLNew x) (cls5 x)))
      (14 * 2 ^ d * (d + 1) ^ 3) := by
  let pairKey : BitString inp → Fin (BitonicSort.arity d) → BitString (d + d) :=
    fun x p => Fin.append (BitString.equivBitVec.symm (postLNew x p))
      (BitString.equivBitVec.symm (alignedL x p))
  have hpairKey : arrayWires pairKey ⊆ s := by
    rintro _ hfn
    obtain ⟨p, bit, rfl⟩ := Set.mem_iUnion.mp hfn
    refine Fin.addCases (fun i => ?_) (fun i => ?_) bit
    · dsimp only
      have h : (fun x => pairKey x p (Fin.castAdd d i)) =
          fun x => (postLNew x p).getLsbD i.val := by
        funext x
        dsimp only [pairKey]
        rw [Fin.append_left]
        rfl
      rw [h]
      exact hpostLNew (Set.mem_iUnion.mpr ⟨p, ⟨i, rfl⟩⟩)
    · dsimp only
      have h : (fun x => pairKey x p (Fin.natAdd d i)) =
          fun x => (alignedL x p).getLsbD i.val := by
        funext x
        dsimp only [pairKey]
        rw [Fin.append_right]
        rfl
      rw [h]
      exact halignedL (Set.mem_iUnion.mpr ⟨p, ⟨i, rfl⟩⟩)
  let btFn : BooleanFunction inp := fun x => step8ComputeBt (alignedL x) (postLNew x) (cls5 x)
  have hbt : Synthesis interpretation s {btFn} (2 ^ d * (6 * (d + d) + 7) + 1) := by
    have hadj := synthesis_adjacentInconsistent s d pairKey cls5 hpairKey hcls5
    refine Synthesis.congr_iff hadj fun x => ?_
    dsimp only [btFn]
    rw [decide_eq_true_eq, step8ComputeBt_eq_true_iff]
    constructor
    · rintro ⟨p, h1, h2⟩
      refine ⟨p, ?_, ?_, h2⟩
      · exact BitVec.eq_of_getLsbD_eq fun i hi => by
          have hc := congrFun h1 (Fin.castAdd d ⟨i, hi⟩)
          dsimp only [pairKey] at hc
          rw [Fin.append_left, Fin.append_left] at hc
          exact hc
      · exact BitVec.eq_of_getLsbD_eq fun i hi => by
          have hc := congrFun h1 (Fin.natAdd d ⟨i, hi⟩)
          dsimp only [pairKey] at hc
          rw [Fin.append_right, Fin.append_right] at hc
          exact hc
    · rintro ⟨p, h1, h2, h3⟩
      refine ⟨p, funext fun bit => ?_, h3⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) bit
      · dsimp only [pairKey]
        rw [Fin.append_left, Fin.append_left, h1]
      · dsimp only [pairKey]
        rw [Fin.append_right, Fin.append_right, h2]
  have hupd : Synthesis interpretation (s ∪ {btFn})
      (Set.range fun p x => alignedFeat x p && btFn x) (2 ^ d) := by
    have hfam := Synthesis.family (I := interpretation) (s := s ∪ {btFn})
      (fun p x => alignedFeat x p && btFn x) (fun _ => 1) fun p =>
        (Synthesis.of_mem (Or.inl (halignedFeat p))).and (Synthesis.of_mem (Or.inr rfl))
    have hpow : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hpow,
      mul_one] using hfam
  refine (hbt.comp hupd).mono Set.Subset.rfl Set.Subset.rfl ?_
  set B := 2 ^ d * (d + 1) ^ 3
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hd_le_cu : d + 1 ≤ (d + 1) ^ 3 := by
    have : (d + 1) ^ 3 = (d + 1) * (d + 1) ^ 2 := by ring
    have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
    nlinarith
  have hcu : 1 ≤ (d + 1) ^ 3 := by omega
  have hB_pos : 1 ≤ B := Nat.mul_pos hpos hcu
  have hlin8 : 2 ^ d * (6 * (d + d) + 7) + 1 ≤ 13 * B := by
    have h12 : 6 * (d + d) + 7 ≤ 12 * (d + 1) ^ 3 := by omega
    have hterm : 2 ^ d * (6 * (d + d) + 7) ≤ 12 * B := by
      calc
        2 ^ d * (6 * (d + d) + 7) ≤ 2 ^ d * (12 * (d + 1) ^ 3) := Nat.mul_le_mul_left _ h12
        _ = 12 * B := by ring
    omega
  have hlin9 : 2 ^ d ≤ B := Nat.le_mul_of_pos_right _ hcu
  have hgoal : 14 * 2 ^ d * (d + 1) ^ 3 = 14 * B := by ring
  omega

/-- One complete iteration (Lines 5–9) of Algorithm 3 can be synthesized in
`53 * 2 ^ d * (d + 1) ^ 3` Boolean gates (independent of `k`!). -/
theorem synthesis_improvedPCwcStep {inp d k : ℕ} (s : Set (BooleanFunction inp))
    (origRows : BitString inp → Fin (BitonicSort.arity d) → Row k)
    (origL : BitString inp → (j : ℕ) → Fin (BitonicSort.arity d) → BitVec d)
    (st : BitString inp → ImprovedState d k) (t : Fin k)
    (hfalse : (fun _ : BitString inp => false) ∈ s)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (horigFeat : ∀ r, (fun x => (origRows x r).features t) ∈ s)
    (horigL : wordArrayWires (fun x => origL x t.val) ⊆ s)
    (hst : improvedStateWires st ⊆ s) :
    Synthesis interpretation s
      (improvedStateWires fun x => improvedPCwcStep (origRows x) (origL x) (st x) t)
      (53 * 2 ^ d * (d + 1) ^ 3) := by
  let b₀ := Synthesis.Builder.start interpretation s
  let b₁ := b₀.add (synthesis_step56 b₀.wires st hfalse htrue hst)
  let postLNew : BitString inp → Fin (BitonicSort.arity d) → BitVec d :=
    fun x => prefixLabels d (step6SamePost (fun p => unpackStep5Feat (step5Sort (st x) p))
      (fun p => unpackStep5PostL (step5Sort (st x) p)))
  let cls5 : BitString inp → Fin (BitonicSort.arity d) → Bool :=
    fun x p => unpackStep5Cls (step5Sort (st x) p)
  let mapL5 : BitString inp → Fin (BitonicSort.arity d) → BitVec d :=
    fun x p => unpackStep5MapL (step5Sort (st x) p)
  let b₂ := b₁.add (synthesis_step7 b₁.wires mapL5
    (fun x r => (origRows x r).features t) (fun x => origL x t.val)
    (Or.inl hfalse) (Or.inl htrue)
    (fun _ h => Or.inr (Or.inr h))
    (fun r => Or.inl (horigFeat r))
    (fun _ h => Or.inl (horigL h)))
  let alignedFeat : BitString inp → Fin (BitonicSort.arity d) → Bool :=
    fun x p => unpackStep7bFeat
      (step7bSort (fun r => unpackStep7aVal (step7aSort (mapL5 x) r))
        (fun r => (origRows x r).features t) (origL x t.val) p)
  let alignedL : BitString inp → Fin (BitonicSort.arity d) → BitVec d :=
    fun x p => unpackStep7bL
      (step7bSort (fun r => unpackStep7aVal (step7aSort (mapL5 x) r))
        (fun r => (origRows x r).features t) (origL x t.val) p)
  let b₃ := b₂.add (synthesis_step89 b₂.wires alignedFeat alignedL postLNew cls5
    (fun p => Or.inr (Or.inl ⟨p, rfl⟩))
    (fun _ h => Or.inr (Or.inr h))
    (fun _ h => Or.inl (Or.inr (Or.inl (Or.inl h))))
    (fun p => Or.inl (Or.inr (Or.inl (Or.inr ⟨p, rfl⟩)))))
  refine b₃.finish ?_ ?_
  · rintro _ ((((hpf | hpl) | hcl) | hml) | hbi)
    · obtain ⟨p, rfl⟩ := hpf
      exact Or.inr (Or.inr ⟨p, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hpl))))
    · obtain ⟨p, rfl⟩ := hcl
      exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨p, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr hml)))
    · obtain ⟨j, rfl⟩ := hbi
      dsimp only
      by_cases hjt : j = t
      · subst hjt
        have h : (fun x => (improvedPCwcStep (origRows x) (origL x) (st x) j).bits j) =
            fun x => step8ComputeBt (alignedL x) (postLNew x) (cls5 x) :=
          funext fun x => improvedPCwcStep_bits_self (origRows x) (origL x) (st x) j
        rw [h]
        exact Or.inr (Or.inl rfl)
      · have h : (fun x => (improvedPCwcStep (origRows x) (origL x) (st x) t).bits j) =
            fun x => (st x).bits j :=
          funext fun x => improvedPCwcStep_bits_ne (origRows x) (origL x) (st x) hjt
        rw [h]
        exact Or.inl (Or.inl (Or.inl (hst (Or.inr ⟨j, rfl⟩))))
  · dsimp only [b₃, b₂, b₁, b₀, Synthesis.Builder.add, Synthesis.Builder.start]
    ring_nf
    omega

/-- Synthesizing the `m`-step loop of Algorithm 3 costs at most `m * (53 * 2 ^ d * (d + 1) ^ 3)`
gates. -/
private theorem synthesis_improvedPCwcLoop {inp d k : ℕ} (s : Set (BooleanFunction inp))
    (origRows : BitString inp → Fin (BitonicSort.arity d) → Row k)
    (origL : BitString inp → (j : ℕ) → Fin (BitonicSort.arity d) → BitVec d)
    (st : BitString inp → ImprovedState d k) (m : ℕ) (hm : m ≤ k)
    (hfalse : (fun _ : BitString inp => false) ∈ s)
    (htrue : (fun _ : BitString inp => true) ∈ s)
    (horigFeat : ∀ j : Fin k, ∀ r, (fun x => (origRows x r).features j) ∈ s)
    (horigL : ∀ j : Fin k, wordArrayWires (fun x => origL x j.val) ⊆ s)
    (hst : improvedStateWires st ⊆ s) :
    Synthesis interpretation s
      (improvedStateWires fun x => improvedPCwcLoop (origRows x) (origL x) (st x) m hm)
      (m * (53 * 2 ^ d * (d + 1) ^ 3)) := by
  induction m generalizing s st with
  | zero =>
    rw [Nat.zero_mul]
    exact Synthesis.of_subset hst
  | succ m ih =>
    let t : Fin k := ⟨m, hm⟩
    have hstep := synthesis_improvedPCwcStep s origRows origL st t hfalse htrue
      (horigFeat t) (horigL t) hst
    let s' := s ∪ improvedStateWires fun x => improvedPCwcStep (origRows x) (origL x) (st x) t
    have hrest := ih s' (fun x => improvedPCwcStep (origRows x) (origL x) (st x) t) (by omega)
      (Or.inl hfalse) (Or.inl htrue) (fun j r => Or.inl (horigFeat j r))
      (fun j _ h => Or.inl (horigL j h)) Set.subset_union_right
    refine (hstep.trans hrest).mono Set.Subset.rfl Set.Subset.rfl ?_
    ring_nf
    omega

/-- Full Boolean circuit synthesis for Algorithm 3: at most `82 * k * 2 ^ d * (d + 1) ^ 3`
De Morgan gates for all `d, k : ℕ`. -/
theorem synthesis_improvedPCwc (d k : ℕ) :
    Synthesis interpretation (inputs (datasetWidth d k))
      (Set.range fun j x => improvedPCwc d k (decodeDataset x) j)
      (82 * k * 2 ^ d * (d + 1) ^ 3) := by
  cases k with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_mul] using
      Synthesis.of_subset (I := interpretation) (s := inputs (datasetWidth d 0))
        (t := Set.range fun j x => improvedPCwc d 0 (decodeDataset x) j)
        (by rintro _ ⟨j, _⟩; exact j.elim0)
  | succ k' =>
    let inp := datasetWidth d (k' + 1)
    let b₀ := Synthesis.Builder.start interpretation (inputs inp)
    let b₁ := b₀.add (synthesis_boolConsts b₀.wires)
    have hfalse : (fun _ : BitString inp => false) ∈ b₁.wires := Or.inr (Or.inl rfl)
    have htrue : (fun _ : BitString inp => true) ∈ b₁.wires := Or.inr (Or.inr rfl)
    have hinit_rows : arrayWires (fun x p => encodeRow ((decodeDataset x).row p)) ⊆ b₁.wires := by
      rintro _ hfn
      obtain ⟨p, bit, rfl⟩ := Set.mem_iUnion.mp hfn
      refine Fin.lastCases ?_ (fun j => ?_) bit
      · dsimp only
        have h : (fun x => encodeRow ((decodeDataset x).row p) (Fin.last (k' + 1))) =
            fun x => x (finProdFinEquiv (p, Fin.last (k' + 1))) := by
          funext x; simp
        rw [h]
        exact Or.inl ⟨finProdFinEquiv (p, Fin.last (k' + 1)), rfl⟩
      · dsimp only
        have h : (fun x => encodeRow ((decodeDataset x).row p) j.castSucc) =
            fun x => x (finProdFinEquiv (p, j.castSucc)) := by
          funext x; simp
        rw [h]
        exact Or.inl ⟨finProdFinEquiv (p, j.castSucc), rfl⟩
    let b₂ := b₁.add (synthesis_bitonicSort b₁.wires (initSortKey (k' + 1)) d
      (fun x p => encodeRow ((decodeDataset x).row p)) hinit_rows)
    let rows₀ : BitString inp → Fin (BitonicSort.arity d) → Row (k' + 1) :=
      fun x => initSortedRows (decodeDataset x)
    have hrows₀_feat : ∀ p j, (fun x => (rows₀ x p).features j) ∈ b₂.wires := fun p j =>
      Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨j.castSucc, funext fun _ => rfl⟩⟩)
    have hrows₀_lbl : ∀ p, (fun x => (rows₀ x p).label) ∈ b₂.wires := fun p =>
      Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨Fin.last (k' + 1), funext fun _ => rfl⟩⟩)
    let b₃ := b₂.add (synthesis_initPrefixEq b₂.wires rows₀ (Or.inl htrue) hrows₀_feat
      (k' + 1) le_rfl)
    have hL₀ : Synthesis interpretation b₃.wires
        (⋃ (j : Fin (k' + 1)), wordArrayWires fun x => initPrefixLabels (rows₀ x) j.val)
        ((k' + 1) * (2 ^ d * (12 * d + 2))) := by
      have h := Synthesis.iUnion (I := interpretation) (s := b₃.wires)
        (fun j : Fin (k' + 1) => wordArrayWires fun x => initPrefixLabels (rows₀ x) j.val)
        (fun _ => 2 ^ d * (12 * d + 2)) fun j =>
          synthesis_prefixLabels b₃.wires d (fun x => initPrefixEq (rows₀ x) j.val)
            (Or.inl (Or.inl hfalse))
            (fun p => Or.inr (Set.mem_iUnion.mpr ⟨⟨j.val, by omega⟩, ⟨p, rfl⟩⟩))
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
    let b₄ := b₃.add hL₀
    let initSt : BitString inp → ImprovedState d (k' + 1) :=
      fun x => improvedInitState (decodeDataset x)
    have hinitSt : improvedStateWires initSt ⊆ b₄.wires := by
      rintro _ ((((hpf | hpl) | hcl) | hml) | hbi)
      · obtain ⟨p, rfl⟩ := hpf
        exact Or.inl (Or.inl (Or.inl hfalse))
      · obtain ⟨p, i, rfl⟩ := Set.mem_iUnion.mp hpl
        dsimp only
        have h : (fun x => ((initSt x).postL p).getLsbD i.val) = fun _ => false := by
          funext x
          dsimp only [initSt]
          rw [improvedInitState_postL, BitVec.getLsbD_zero]
        rw [h]
        exact Or.inl (Or.inl (Or.inl hfalse))
      · obtain ⟨p, rfl⟩ := hcl
        exact Or.inl (Or.inl (hrows₀_lbl p))
      · obtain ⟨p, i, rfl⟩ := Set.mem_iUnion.mp hml
        dsimp only
        cases h : (BitVec.ofNat d p.val).getLsbD i.val
        · have hf : (fun x => ((initSt x).mapL p).getLsbD i.val) = fun _ => false := by
            funext x
            dsimp only [initSt]
            rw [improvedInitState_mapL]
            exact h
          rw [hf]
          exact Or.inl (Or.inl (Or.inl hfalse))
        · have ht : (fun x => ((initSt x).mapL p).getLsbD i.val) = fun _ => true := by
            funext x
            dsimp only [initSt]
            rw [improvedInitState_mapL]
            exact h
          rw [ht]
          exact Or.inl (Or.inl (Or.inl htrue))
      · obtain ⟨j, rfl⟩ := hbi
        exact Or.inl (Or.inl (Or.inl hfalse))
    let b₅ := b₄.add (synthesis_improvedPCwcLoop b₄.wires rows₀
      (fun x => initPrefixLabels (rows₀ x)) initSt (k' + 1) le_rfl
      (Or.inl (Or.inl (Or.inl hfalse))) (Or.inl (Or.inl (Or.inl htrue)))
      (fun j r => Or.inl (Or.inl (hrows₀_feat r j)))
      (fun j _ h => Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
      hinitSt)
    refine b₅.finish ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact Or.inr (Or.inr ⟨j, rfl⟩)
    · dsimp only [b₅, b₄, b₃, b₂, b₁, b₀, Synthesis.Builder.add, Synthesis.Builder.start]
      set B := (k' + 1) * 2 ^ d * (d + 1) ^ 3
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hd_le_cu : d + 1 ≤ (d + 1) ^ 3 := by
        have : (d + 1) ^ 3 = (d + 1) * (d + 1) ^ 2 := by ring
        have hsq : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow 2 (d + 1) (Nat.succ_pos d)
        nlinarith
      have hcu : 1 ≤ (d + 1) ^ 3 := by omega
      have hB_pos : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k') hpos) hcu
      have hs1 : 2 * d * (d + 1) * 2 ^ d * ((k' + 1) + (k' + 1 + 1) + 1) ≤ 8 * B := by
        have hk : (k' + 1) + (k' + 1 + 1) + 1 ≤ 4 * (k' + 1) := by omega
        have hd_le : d * (d + 1) ≤ (d + 1) ^ 3 := by
          have h1 : d * (d + 1) ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right _ (Nat.le_succ d)
          have h2 : (d + 1) * (d + 1) ≤ (d + 1) * (d + 1) * (d + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
          linarith [show (d + 1) ^ 3 = (d + 1) * (d + 1) * (d + 1) by ring]
        calc
          2 * d * (d + 1) * 2 ^ d * ((k' + 1) + (k' + 1 + 1) + 1)
              ≤ 2 * d * (d + 1) * 2 ^ d * (4 * (k' + 1)) := Nat.mul_le_mul_left _ hk
          _ = 8 * (k' + 1) * 2 ^ d * (d * (d + 1)) := by ring
          _ ≤ 8 * (k' + 1) * 2 ^ d * (d + 1) ^ 3 := Nat.mul_le_mul_left _ hd_le
          _ = 8 * B := by ring
      have hpeq_le : (k' + 1) * (7 * 2 ^ d) ≤ 7 * B := by
        calc
          (k' + 1) * (7 * 2 ^ d) = 7 * ((k' + 1) * 2 ^ d) := by ring
          _ ≤ 7 * ((k' + 1) * 2 ^ d * (d + 1) ^ 3) :=
                Nat.mul_le_mul_left 7 (Nat.le_mul_of_pos_right _ hcu)
          _ = 7 * B := by ring
      have hlab_le : (k' + 1) * (2 ^ d * (12 * d + 2)) ≤ 12 * B := by
        have h12 : 12 * d + 2 ≤ 12 * (d + 1) ^ 3 := by omega
        calc
          (k' + 1) * (2 ^ d * (12 * d + 2))
              = (k' + 1) * 2 ^ d * (12 * d + 2) := by ring
          _ ≤ (k' + 1) * 2 ^ d * (12 * (d + 1) ^ 3) := Nat.mul_le_mul_left _ h12
          _ = 12 * B := by ring
      have hloop_eq : (k' + 1) * (53 * 2 ^ d * (d + 1) ^ 3) = 53 * B := by ring
      have hgoal : 82 * (k' + 1) * 2 ^ d * (d + 1) ^ 3 = 82 * B := by ring
      omega

/-- Theorem 2 (circuit existence & gate complexity, `main.tex:463`): there exists a De Morgan
Boolean circuit computing Algorithm 3 (hence `cwcDescending`) of size at most
`82 * k * 2 ^ d * (d + 1) ^ 3`. -/
theorem exists_improvedPCwc_circuit (d k : ℕ) :
    ∃ c : Circuit Boolean.signature (datasetWidth d k) k,
      (∀ D : Dataset (BitonicSort.arity d) k,
        bitsToSubset (c.eval interpretation (encodeDataset D)) = cwcDescending D) ∧
      c.size ≤ 82 * k * 2 ^ d * (d + 1) ^ 3 := by
  obtain ⟨c, hcomp, hsize⟩ := (synthesis_improvedPCwc d k).exists_circuit_outputs
  refine ⟨c, fun D => ?_, hsize⟩
  have heval : c.eval interpretation (encodeDataset D) = improvedPCwc d k D := by
    funext j
    have := congrFun (hcomp (encodeDataset D)) j
    simpa only [decodeDataset_encodeDataset] using this
  rw [heval]
  exact improvedPCwc_eq_cwcDescending d k D

/-- Theorem 2 (time complexity for arbitrary `n ≥ 1`, `main.tex:463`): the Boolean circuit for
Algorithm 3 on an `n`-sample, `k`-feature dataset (padded to `2 ^ padDepth n`) has size
`≤ 1312 * k * n * (Nat.log 2 n + 1) ^ 3 = O(k n log³ n)`. -/
theorem exists_improvedPCwc_circuit_of_size {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ c : Circuit Boolean.signature (datasetWidth (padDepth n) k) k,
      (∀ D : Dataset n k,
        bitsToSubset (c.eval interpretation (encodePaddedDataset D)) = cwcDescending D) ∧
      c.size ≤ 1312 * k * n * (Nat.log 2 n + 1) ^ 3 := by
  obtain ⟨c, hcomp, hsize⟩ := (synthesis_improvedPCwc (padDepth n) k).exists_circuit_outputs
  refine ⟨c, fun D => ?_, ?_⟩
  · have heval : c.eval interpretation (encodePaddedDataset D) =
        improvedPCwc (padDepth n) k (decodeDataset (encodePaddedDataset D)) := by
      funext j
      exact congrFun (hcomp (encodePaddedDataset D)) j
    rw [heval]
    exact improvedPCwc_padded_eq_cwcDescending D
  · have hpow : 2 ^ padDepth n ≤ 2 * n := (two_pow_padDepth_lt_two_mul hn).le
    have hlog : padDepth n + 1 ≤ 2 * (Nat.log 2 n + 1) := by
      have := padDepth_le_log_add_one n
      omega
    have hcube : (padDepth n + 1) ^ 3 ≤ 8 * (Nat.log 2 n + 1) ^ 3 := by
      calc
        (padDepth n + 1) ^ 3 ≤ (2 * (Nat.log 2 n + 1)) ^ 3 := Nat.pow_le_pow_left hlog 3
        _ = 8 * (Nat.log 2 n + 1) ^ 3 := by ring
    calc
      c.size ≤ 82 * k * 2 ^ padDepth n * (padDepth n + 1) ^ 3 := hsize
      _ ≤ 82 * k * (2 * n) * (8 * (Nat.log 2 n + 1) ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (82 * k) hpow) hcube
      _ = 1312 * k * n * (Nat.log 2 n + 1) ^ 3 := by ring

/-! ### Space Complexity of Algorithm 3 (`O(kn)` Words, `O(kn log n)` Bits) -/

/-- Working-memory word count of Algorithm 3: `(k + 1) * N` words for `(D, F, C)`, `k * N`
integer label words for `L[1..k][1..N]`, `4 * N` words for `PostL`, `MapL`, `MapL⁻¹`, and
current feature column `f_t`, plus `k` output bits `b[1..k]` (`main.tex:506-508`). -/
@[expose] def improvedPCwcWordSpace (d k : ℕ) : ℕ :=
  (k + 1) * BitonicSort.arity d + k * BitonicSort.arity d + 4 * BitonicSort.arity d + k

/-- Working-memory encrypted-bit count of Algorithm 3 (explicitly counting `d = ⌈log₂ N⌉` bits
per integer entry of `L`, `PostL`, `MapL`, `MapL⁻¹`). -/
@[expose] def improvedPCwcBitSpace (d k : ℕ) : ℕ :=
  (k + 1) * BitonicSort.arity d + k * BitonicSort.arity d * d +
    (3 * d + 1) * BitonicSort.arity d + k

/-- Theorem 2 (space complexity, `main.tex:463, 506-508`): Algorithm 3 uses `O(kn)` words
(`≤ 15 * k * n` for all `n ≥ 1, k ≥ 1`). -/
theorem improvedPCwcWordSpace_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    improvedPCwcWordSpace (padDepth n) k ≤ 15 * k * n := by
  have hpow : BitonicSort.arity (padDepth n) ≤ 2 * n := by
    rw [BitonicSort.arity_eq_two_pow]
    exact (two_pow_padDepth_lt_two_mul hn).le
  unfold improvedPCwcWordSpace
  have h1 : (k + 1) * BitonicSort.arity (padDepth n) ≤ (2 * k) * (2 * n) :=
    Nat.mul_le_mul (by omega) hpow
  have h2 : k * BitonicSort.arity (padDepth n) ≤ k * (2 * n) :=
    Nat.mul_le_mul_left k hpow
  have h3 : 4 * BitonicSort.arity (padDepth n) ≤ (4 * k) * (2 * n) :=
    Nat.mul_le_mul (by omega) hpow
  have h4 : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega)
  linarith

/-- Bit-level space bound for Algorithm 3: `O(k n log n)` encrypted bits when counting each
`⌈log₂ n⌉`-bit label explicitly. -/
theorem improvedPCwcBitSpace_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    improvedPCwcBitSpace (padDepth n) k ≤ 15 * k * n * (Nat.log 2 n + 1) := by
  have hpow : BitonicSort.arity (padDepth n) ≤ 2 * n := by
    rw [BitonicSort.arity_eq_two_pow]
    exact (two_pow_padDepth_lt_two_mul hn).le
  have hlog : padDepth n ≤ Nat.log 2 n + 1 := padDepth_le_log_add_one n
  unfold improvedPCwcBitSpace
  have h1 : (k + 1) * BitonicSort.arity (padDepth n) ≤ 4 * k * n * (Nat.log 2 n + 1) := by
    have ha : (k + 1) * BitonicSort.arity (padDepth n) ≤ (2 * k) * (2 * n) :=
      Nat.mul_le_mul (by omega) hpow
    have hb : (2 * k) * (2 * n) = 4 * k * n := by ring
    have hc : 4 * k * n ≤ 4 * k * n * (Nat.log 2 n + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have h2 : k * BitonicSort.arity (padDepth n) * padDepth n ≤
      2 * k * n * (Nat.log 2 n + 1) := by
    calc
      k * BitonicSort.arity (padDepth n) * padDepth n
          ≤ k * (2 * n) * (Nat.log 2 n + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left k hpow) hlog
      _ = 2 * k * n * (Nat.log 2 n + 1) := by ring
  have h3 : (3 * padDepth n + 1) * BitonicSort.arity (padDepth n) ≤
      8 * k * n * (Nat.log 2 n + 1) := by
    have ha : 3 * padDepth n + 1 ≤ 4 * k * (Nat.log 2 n + 1) := by nlinarith
    calc
      (3 * padDepth n + 1) * BitonicSort.arity (padDepth n)
          ≤ (4 * k * (Nat.log 2 n + 1)) * (2 * n) := Nat.mul_le_mul ha hpow
      _ = 8 * k * n * (Nat.log 2 n + 1) := by ring
  have h4 : k ≤ k * n * (Nat.log 2 n + 1) :=
    (Nat.le_mul_of_pos_right k (by omega : 0 < n)).trans
      (Nat.le_mul_of_pos_right (k * n) (Nat.succ_pos _))
  linarith

/-! ### Full Theorem 2 on Outsourced FHE Ciphertexts & Joint Non-Vacuity Witness -/

/-- **Theorem 2 (`\label{Th2}`, `main.tex:461-509`)**: Algorithm 3 (improved pCWC) executed in a
single round over any correct, fixed-width, bootstrappable FHE scheme (`FixedKey.evaluateCircuit`)
simulates plaintext CWC (`cwcDescending`) without intermediate decryption, improving the
Boolean/FHE gate complexity from `O(k² n log³ n)` to `O(k n log³ n)` while maintaining `O(kn)`
word-space complexity (for `n ≥ 1, k ≥ 1`). -/
theorem theorem2_improvedPCwc_fhe {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (dec : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable dec) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ c : Circuit Boolean.signature (datasetWidth (padDepth n) k) k,
      c.size ≤ 1312 * k * n * (Nat.log 2 n + 1) ^ 3 ∧
      improvedPCwcWordSpace (padDepth n) k ≤ 15 * k * n ∧
      (∀ (D : Dataset n k) (sec : ℕ) (keys : List Bool × List Bool),
        keys ∈ (ProbComp.eval (E.keyGen sec)).support →
        ∀ (encryptedKey : List (List Bool)),
          E.FreshInputs sec keys.1 keys.2 encryptedKey →
          ∀ (inputs : List (List Bool)),
            E.EncryptedWires ciphertextWidth sec keys.2
              (List.ofFn (encodePaddedDataset D)) inputs →
            ∀ (outputs : List (List Bool)),
              outputs ∈ (ProbComp.eval
                (FixedKey.evaluateCircuit dec sec keys.1 encryptedKey inputs
                  (datasetWidth (padDepth n) k) c.code)).support →
              E.EncryptedWires ciphertextWidth sec keys.2
                (List.ofFn (subsetToBits (cwcDescending D))) outputs) := by
  obtain ⟨c, hsim, hsize⟩ := exists_improvedPCwc_circuit_of_size hn k
  refine ⟨c, hsize, improvedPCwcWordSpace_le hn hk, ?_⟩
  intro D sec keys hkeys encryptedKey hlink inputs hinputs outputs houtputs
  have heval := FixedKey.encryptedWires_evaluateCircuit dec hE hwidth hboot sec keys hkeys
    encryptedKey hlink c (encodePaddedDataset D) inputs hinputs outputs houtputs
  have hbits : c.eval interpretation (encodePaddedDataset D) = subsetToBits (cwcDescending D) := by
    rw [← hsim D, subsetToBits_bitsToSubset]
  rwa [hbits] at heval

/-- Any consistent subset of Table 2 has cardinality at least `2` (no single feature determines
`C`). -/
private theorem table2_cwcDescending_card_ge_two :
    2 ≤ (cwcDescending table2Dataset).card := by
  by_contra hlt
  push Not at hlt
  have hcons := (cwcDescending_isMinimalConsistent table2Dataset table2_isConsistent_univ).1
  by_cases h0 : (cwcDescending table2Dataset).card = 0
  · have hempty : cwcDescending table2Dataset = ∅ := Finset.card_eq_zero.mp h0
    rw [hempty] at hcons
    exact Bool.false_ne_true (hcons ⟨0, by decide⟩ ⟨4, by decide⟩ (by simp))
  · have h1 : (cwcDescending table2Dataset).card = 1 := by omega
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h1
    rw [hf] at hcons
    fin_cases f
    · exact Bool.false_ne_true (hcons ⟨0, by decide⟩ ⟨4, by decide⟩ (by
        intro g hg; simp only [Finset.mem_singleton] at hg; subst hg; rfl))
    · exact Bool.false_ne_true (hcons ⟨1, by decide⟩ ⟨4, by decide⟩ (by
        intro g hg; simp only [Finset.mem_singleton] at hg; subst hg; rfl))
    · exact Bool.false_ne_true (hcons ⟨0, by decide⟩ ⟨4, by decide⟩ (by
        intro g hg; simp only [Finset.mem_singleton] at hg; subst hg; rfl))
    · exact Bool.false_ne_true (hcons ⟨0, by decide⟩ ⟨4, by decide⟩ (by
        intro g hg; simp only [Finset.mem_singleton] at hg; subst hg; rfl))
    · exact Bool.false_ne_true (hcons ⟨0, by decide⟩ ⟨6, by decide⟩ (by
        intro g hg; simp only [Finset.mem_singleton] at hg; subst hg; rfl))

/-- Intended-domain joint non-vacuity witness for Theorems 1 and 2 (`theorem1_naivePCwc_fhe` and
`theorem2_improvedPCwc_fhe`): instantiated with the lattice-based GSW FHE scheme
(`Cslib.Crypto.Homomorphic.GSW.DepthParameters`) and the non-degenerate 8-sample, 5-feature
Table 2 dataset (`table2Dataset`), certifying that all scheme, key, ciphertext, and evaluation
support hypotheses are jointly inhabited and yield a minimal consistent subset of size `≥ 2`. -/
theorem theorems_joint_nonvacuity (sec : ℕ) :
    ∃ (E : Scheme) (sw cw : ℕ → ℕ) (dec : DecryptionCircuits E sw cw),
      E.Correct ∧ E.FixedWidth sw cw ∧ Scheme.Bootstrappable dec ∧
      IsMinimalConsistent table2Dataset (cwcDescending table2Dataset) ∧
      2 ≤ (cwcDescending table2Dataset).card ∧
      ∃ (c₁ c₂ : Circuit Boolean.signature (datasetWidth (padDepth 8) 5) 5),
        c₁.size ≤ 576 * 5 ^ 2 * 8 * (Nat.log 2 8 + 1) ^ 3 ∧
        c₂.size ≤ 1312 * 5 * 8 * (Nat.log 2 8 + 1) ^ 3 ∧
        ∃ (keys : List Bool × List Bool) (encryptedKey inputs out₁ out₂ : List (List Bool)),
          keys ∈ (ProbComp.eval (E.keyGen sec)).support ∧
          E.FreshInputs sec keys.1 keys.2 encryptedKey ∧
          E.EncryptedWires cw sec keys.2
            (List.ofFn (encodePaddedDataset table2Dataset)) inputs ∧
          out₁ ∈ (ProbComp.eval
            (FixedKey.evaluateCircuit dec sec keys.1 encryptedKey inputs
              (datasetWidth (padDepth 8) 5) c₁.code)).support ∧
          out₂ ∈ (ProbComp.eval
            (FixedKey.evaluateCircuit dec sec keys.1 encryptedKey inputs
              (datasetWidth (padDepth 8) 5) c₂.code)).support ∧
          E.EncryptedWires cw sec keys.2
            (List.ofFn (subsetToBits (cwcDescending table2Dataset))) out₁ ∧
          E.EncryptedWires cw sec keys.2
            (List.ofFn (subsetToBits (cwcDescending table2Dataset))) out₂ := by
  have hE := GSW.DepthParameters.correct
  have hwidth := GSW.DepthParameters.fixedWidth
  have hboot := GSW.DepthParameters.bootstrappable
  obtain ⟨c₁, hs₁, _, heval₁⟩ := theorem1_naivePCwc_fhe GSW.DepthParameters.decryptionCircuits
    hE hwidth hboot (n := 8) (k := 5) (by decide) (by decide)
  obtain ⟨c₂, hs₂, _, heval₂⟩ := theorem2_improvedPCwc_fhe GSW.DepthParameters.decryptionCircuits
    hE hwidth hboot (n := 8) (k := 5) (by decide) (by decide)
  have hmin : IsMinimalConsistent table2Dataset (cwcDescending table2Dataset) :=
    cwcDescending_isMinimalConsistent table2Dataset table2_isConsistent_univ
  obtain ⟨keys, hkeys⟩ :=
    (ProbComp.eval (GSW.DepthParameters.scheme.keyGen sec)).support_nonempty
  obtain ⟨encryptedKey, henckey⟩ :=
    (ProbComp.eval (GSW.DepthParameters.scheme.encryptBits sec keys.1 keys.2)).support_nonempty
  have hlink : GSW.DepthParameters.scheme.FreshInputs sec keys.1 keys.2 encryptedKey :=
    (GSW.DepthParameters.scheme.mem_support_encryptBits_iff sec keys.1 keys.2 encryptedKey).mp
      henckey
  obtain ⟨inputs, hfresh_in⟩ :=
    (ProbComp.eval (GSW.DepthParameters.scheme.encryptBits sec keys.1
      (List.ofFn (encodePaddedDataset table2Dataset)))).support_nonempty
  have hinputs : GSW.DepthParameters.scheme.EncryptedWires GSW.DepthParameters.ciphertextWidth
      sec keys.2 (List.ofFn (encodePaddedDataset table2Dataset)) inputs :=
    ((GSW.DepthParameters.scheme.mem_support_encryptBits_iff _ _ _ _).mp
      hfresh_in).encryptedWires hE hwidth hkeys
  obtain ⟨out₁, hout₁⟩ :=
    (ProbComp.eval (FixedKey.evaluateCircuit GSW.DepthParameters.decryptionCircuits sec keys.1
      encryptedKey inputs (datasetWidth (padDepth 8) 5) c₁.code)).support_nonempty
  obtain ⟨out₂, hout₂⟩ :=
    (ProbComp.eval (FixedKey.evaluateCircuit GSW.DepthParameters.decryptionCircuits sec keys.1
      encryptedKey inputs (datasetWidth (padDepth 8) 5) c₂.code)).support_nonempty
  exact ⟨GSW.DepthParameters.scheme, GSW.DepthParameters.secretWidth,
    GSW.DepthParameters.ciphertextWidth, GSW.DepthParameters.decryptionCircuits,
    hE, hwidth, hboot, hmin, table2_cwcDescending_card_ge_two, c₁, c₂, hs₁, hs₂,
    keys, encryptedKey, inputs, out₁, out₂, hkeys, hlink, hinputs, hout₁, hout₂,
    heval₁ table2Dataset sec keys hkeys encryptedKey hlink inputs hinputs out₁ hout₁,
    heval₂ table2Dataset sec keys hkeys encryptedKey hlink inputs hinputs out₂ hout₂⟩

end Papers.arxiv_2505_12869
