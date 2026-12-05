module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.Defs
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neighborhood Balanced $k$-Colorings of Regular Graph Classes

Formalizes the complete graph, complete multipartite graph, and circulant graph results of
Almeida, Gupta, Pawar, and Singh, *Neighborhood Balanced $k$-Coloring of Graphs*
(`arXiv:2509.06003v2`, Section 4, `examples_nbc.tex:11-132`, plus `3nbc_c18.tikz` and
`4nbc_c24.tikz`):

- **Complete graphs**: `not_admitsKNBC_completeGraph`,
  `not_admitsKNBC_top_fin`.
- **Complete multipartite graphs**:
  `admitsKNBC_completeMultipartiteGraphFin_iff`.
- **Circulant graphs** (`examples_nbc.tex:43-132`):
  - `circulantNeighborEquiv` and `isRegularOfDegree_circulantGraph_of_strictMono`: exact $2s$-fold
    neighborhood structure and regularity of `circulantGraph (Set.range fun j ↦ (d j : ZMod n))`.
  - Disproofs of the literal non-coprime hypotheses on `\label{circ4k+2}`, and
    the combined circulant theorem (`examples_nbc.tex:114-117`):
    `circulant_odd_noncoprime_counterexample` ($C_{63}(3,6,\dots,27)$ at $k = 4$, $2k+1 = 9$,
    $p = 3$), `circulant_even_noncoprime_counterexample` ($C_{20}(1,3,5,7)$ at $k = 2$, $2k = 4$,
    $p = 2$), and `circulant_combined_noncoprime_counterexample` ($C_{24}(3,6,9)$ at $k = 3$,
    modulus $2k = 6$, $p = 3$).
  - Sharp repaired arithmetic-progression circulant theorems (`Nat.Coprime p _`, and modulus `k`
    for the combined theorem): `admitsKNBC_circulant_coprime`, `admitsKNBC_circulant_odd`,
    `admitsKNBC_circulant_even`, and `admitsKNBC_circulant_of_arith`, plus specializations
    `admitsKNBC_circulant_18_1_3_5` (`3nbc_c18.tikz`) and `admitsKNBC_circulant_24_1_4_7_10`
    (`4nbc_c24.tikz`).
  - Balanced-residue circulant theorem (`examples_nbc.tex:121-132`):
    `admitsKNBC_circulant_balanced_residues`.

## Source correspondence

- `examples_nbc.tex:11-13`: `not_admitsKNBC_completeGraph`,
  `not_admitsKNBC_top_fin`.
- `examples_nbc.tex:15-36`:
  `admitsKNBC_completeMultipartiteGraphFin_iff`.
- `examples_nbc.tex:43-117` (`\label{circ4k+2}` at `51-77`, `\label{circ4k}` at `86-111`, combined
  theorem at `114-117`, `3nbc_c18.tikz` at `43-49`, `4nbc_c24.tikz` at `79-84`):
  `circulant_odd_noncoprime_counterexample`, `circulant_even_noncoprime_counterexample`,
  `circulant_combined_noncoprime_counterexample`, `admitsKNBC_circulant_coprime`,
  `admitsKNBC_circulant_odd`, `admitsKNBC_circulant_even`, `admitsKNBC_circulant_of_arith`,
  `admitsKNBC_circulant_18_1_3_5`, `admitsKNBC_circulant_24_1_4_7_10`.
- `examples_nbc.tex:121-132`: `admitsKNBC_circulant_balanced_residues`.

## Formalization notes

- `examples_nbc.tex:51-54`, `examples_nbc.tex:86-89`, and
  `examples_nbc.tex:114-117` (combined theorem) assume only `p ≢ 0` rather than `gcd(p, ·) = 1`.
  This fails when the modulus is composite, as witnessed by
  `circulant_odd_noncoprime_counterexample` ($C_{63}(3,6,\dots,27)$, $9$-NBC, $p = 3$) and
  `circulant_even_noncoprime_counterexample` ($C_{20}(1,3,5,7)$, $4$-NBC, $p = 2$).
- In addition, the combined theorem (`examples_nbc.tex:114-117`) retains `2k` instead of `k` in
  `n ≡ 0 (mod 2k)`, `a_{i+1} - a_i ≡ p (mod 2k)`, and `p ≢ 0 (mod 2k)`, which fails even for
  prime $k = 3$ as witnessed by `circulant_combined_noncoprime_counterexample` ($C_{24}(3,6,9)$,
  $3$-NBC, $p = 3$, modulus `2k = 6`).
- Requiring `Nat.Coprime p _` and using modulus `k` (rather than `2k`) in the combined theorem
  yields the repaired theorems above.
-/

public section

namespace Papers.arxiv_2509_06003

/-! ### Section 1: Complete Graphs -/

section CompleteGraph

/-- Lemma (`\label{completegraph}`, `examples_nbc.tex:11-13`): a complete graph on more than
one vertex admits no neighborhood-balanced $k$-coloring for any `k ≥ 2`. -/
theorem not_admitsKNBC_completeGraph {V : Type*} [Fintype V]
    (hV : 1 < Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    ¬ AdmitsKNBC (⊤ : SimpleGraph V) k := by
  classical
  intro hG
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  have hdeg : ∀ u : V, (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph V).neighborFinset u = ({u} : Finset V)ᶜ := by
      ext w
      simp [ne_comm]
    rw [hnb, Finset.card_compl, Finset.card_singleton]
  have hk_sub : k ∣ Fintype.card V - 1 := by
    simpa only [hdeg v] using admitsKNBC_dvd_degree hG v
  have hk_card : k ∣ Fintype.card V :=
    dvd_card_of_regular (by omega : 0 < Fintype.card V - 1) hdeg hG
  have hk_one : k ∣ 1 := by
    have hsub := Nat.dvd_sub hk_card hk_sub
    have h1 : Fintype.card V - (Fintype.card V - 1) = 1 := by omega
    rwa [h1] at hsub
  have hk_le : k ≤ 1 := Nat.le_of_dvd zero_lt_one hk_one
  omega

/-- Specialization of `not_admitsKNBC_completeGraph` to `Fin n`. -/
theorem not_admitsKNBC_top_fin {n k : ℕ} (hn : 1 < n) (hk : 2 ≤ k) :
    ¬ AdmitsKNBC (⊤ : SimpleGraph (Fin n)) k :=
  not_admitsKNBC_completeGraph (by simpa using hn) hk

end CompleteGraph

/-! ### Section 2: Complete Multipartite Graphs -/

section CompleteMultipartite

private lemma card_fin_filter_mod_eq {m k : ℕ} (hk : 0 < k) (hkm : k ∣ m) (r : Fin k) :
    ((Finset.univ : Finset (Fin m)).filter fun x ↦ x.1 % k = r.1).card = m / k := by
  obtain ⟨q, rfl⟩ := hkm
  have hdiv : k * q / k = q := Nat.mul_div_cancel_left q hk
  have hbij : ((Finset.univ : Finset (Fin (k * q))).filter fun x ↦ x.1 % k = r.1).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij (fun (x : Fin (k * q)) _ ↦ ⟨x.1 / k, Nat.div_lt_of_lt_mul x.2⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := (Finset.mem_filter.mp hx₁).2
      have hx₂' := (Finset.mem_filter.mp hx₂).2
      have hq : x₁.1 / k = x₂.1 / k := congrArg Fin.val heq
      ext
      calc
        x₁.1 = k * (x₁.1 / k) + x₁.1 % k := (Nat.div_add_mod x₁.1 k).symm
        _ = k * (x₂.1 / k) + x₂.1 % k := by rw [hq, hx₁', hx₂']
        _ = x₂.1 := Nat.div_add_mod x₂.1 k
    · intro t _
      have hlt : r.1 + t.1 * k < k * q := by nlinarith [r.2, t.2]
      refine ⟨⟨r.1 + t.1 * k, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      · ext
        dsimp only
        rw [add_comm, mul_comm t.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, add_zero]
  rw [hdiv, hbij, Finset.card_univ, Fintype.card_fin]

private def partColorCount {p k : ℕ} {n : Fin p → ℕ}
    (c : (Σ i : Fin p, Fin (n i)) → Fin k) (ℓ : Fin p) (i : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin (n ℓ))).filter fun x ↦ c ⟨ℓ, x⟩ = i).card

private lemma sum_partColorCount_eq_colorVertexCount {p k : ℕ} {n : Fin p → ℕ}
    (c : (Σ i : Fin p, Fin (n i)) → Fin k) (i : Fin k) :
    ∑ ℓ : Fin p, partColorCount c ℓ i = colorVertexCount c i := by
  rw [colorVertexCount_def, colorClassFinset_def]
  simp only [partColorCount]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
  · rintro ⟨ℓ, x⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  · rintro ⟨ℓ₁, x₁⟩ _ ⟨ℓ₂, x₂⟩ _ heq
    cases heq
    rfl
  · rintro ⟨ℓ, x⟩ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨ℓ, x⟩, by simp [hx], rfl⟩

private lemma sum_partColorCount_eq_part {p k : ℕ} {n : Fin p → ℕ}
    (c : (Σ i : Fin p, Fin (n i)) → Fin k) (ℓ : Fin p) :
    ∑ i : Fin k, partColorCount c ℓ i = n ℓ := by
  simp_rw [partColorCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private lemma colorNeighborCount_completeMultipartiteGraphFin_add {p k : ℕ} {n : Fin p → ℕ}
    (c : (Σ i : Fin p, Fin (n i)) → Fin k) (v : Σ i : Fin p, Fin (n i)) (i : Fin k) :
    colorNeighborCount (SimpleGraph.completeMultipartiteGraphFin n) c i v +
      partColorCount c v.1 i = colorVertexCount c i := by
  classical
  let G := SimpleGraph.completeMultipartiteGraphFin n
  have hnb : colorNeighborCount G c i v =
      ∑ m ∈ Finset.univ.erase v.1, partColorCount c m i := by
    rw [colorNeighborCount_eq_card_filter, SimpleGraph.neighborFinset_completeMultipartiteGraphFin]
    simp only [partColorCount]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
    · rintro ⟨m, y⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, and_true] at hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1, hx.2⟩
    · rintro ⟨m₁, y₁⟩ _ ⟨m₂, y₂⟩ _ heq
      cases heq
      rfl
    · rintro ⟨m, y⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨m, y⟩, by simp [hx.1, hx.2], rfl⟩
  rw [hnb, Finset.sum_erase_add _ (fun m ↦ partColorCount c m i) (Finset.mem_univ v.1),
    sum_partColorCount_eq_colorVertexCount]

/-- Theorem (`\label{th:multipartite}`, `examples_nbc.tex:15-36`): for `p ≥ 2` and positive part
sizes `n i > 0`, the complete multipartite graph `completeMultipartiteGraphFin n` admits a
neighborhood-balanced $k$-coloring if and only if `k ∣ n i` for every `i : Fin p`. -/
theorem admitsKNBC_completeMultipartiteGraphFin_iff {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k)
    {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i) :
    AdmitsKNBC (SimpleGraph.completeMultipartiteGraphFin n) k ↔ ∀ i : Fin p, k ∣ n i := by
  classical
  let G := SimpleGraph.completeMultipartiteGraphFin n
  rw [admitsKNBC_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [isKNBC_iff] at hc
    have hV_eq : ∀ i j : Fin k, colorVertexCount c i = colorVertexCount c j := by
      intro i j
      let vrep : Fin p → Σ ℓ : Fin p, Fin (n ℓ) := fun ℓ ↦ ⟨ℓ, ⟨0, hn ℓ⟩⟩
      have hsum_eq : ∀ r : Fin k,
          (∑ ℓ : Fin p, colorNeighborCount G c r (vrep ℓ)) + colorVertexCount c r =
            p * colorVertexCount c r := by
        intro r
        have hpt : ∀ ℓ : Fin p,
            colorNeighborCount G c r (vrep ℓ) + partColorCount c ℓ r = colorVertexCount c r :=
          fun ℓ ↦ colorNeighborCount_completeMultipartiteGraphFin_add c (vrep ℓ) r
        calc
          (∑ ℓ : Fin p, colorNeighborCount G c r (vrep ℓ)) + colorVertexCount c r
              = ∑ ℓ : Fin p, (colorNeighborCount G c r (vrep ℓ) + partColorCount c ℓ r) := by
                rw [Finset.sum_add_distrib, sum_partColorCount_eq_colorVertexCount]
          _ = ∑ _ℓ : Fin p, colorVertexCount c r := Finset.sum_congr rfl fun ℓ _ ↦ hpt ℓ
          _ = p * colorVertexCount c r := by simp
      have hmul_eq : (p - 1) * colorVertexCount c i = (p - 1) * colorVertexCount c j := by
        have hnb_sum : ∑ ℓ : Fin p, colorNeighborCount G c i (vrep ℓ) =
            ∑ ℓ : Fin p, colorNeighborCount G c j (vrep ℓ) :=
          Finset.sum_congr rfl fun ℓ _ ↦ hc (vrep ℓ) i j
        have hi := hsum_eq i
        have hj := hsum_eq j
        have hp_split : p = (p - 1) + 1 := by omega
        have hi' : (p - 1) * colorVertexCount c i + colorVertexCount c i =
            p * colorVertexCount c i := by
          calc
            (p - 1) * colorVertexCount c i + colorVertexCount c i
                = ((p - 1) + 1) * colorVertexCount c i := by ring
            _ = p * colorVertexCount c i := by rw [← hp_split]
        have hj' : (p - 1) * colorVertexCount c j + colorVertexCount c j =
            p * colorVertexCount c j := by
          calc
            (p - 1) * colorVertexCount c j + colorVertexCount c j
                = ((p - 1) + 1) * colorVertexCount c j := by ring
            _ = p * colorVertexCount c j := by rw [← hp_split]
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) hmul_eq
    intro ℓ
    have hA_eq : ∀ i j : Fin k, partColorCount c ℓ i = partColorCount c ℓ j := by
      intro i j
      let vℓ : Σ m : Fin p, Fin (n m) := ⟨ℓ, ⟨0, hn ℓ⟩⟩
      have hi : colorNeighborCount G c i vℓ + partColorCount c ℓ i = colorVertexCount c i :=
        colorNeighborCount_completeMultipartiteGraphFin_add c vℓ i
      have hj : colorNeighborCount G c j vℓ + partColorCount c ℓ j = colorVertexCount c j :=
        colorNeighborCount_completeMultipartiteGraphFin_add c vℓ j
      have hnb : colorNeighborCount G c i vℓ = colorNeighborCount G c j vℓ := hc vℓ i j
      have hV := hV_eq i j
      omega
    let i₀ : Fin k := ⟨0, hk⟩
    have hsum_n := sum_partColorCount_eq_part c ℓ
    have hconst : ∀ i : Fin k, partColorCount c ℓ i = partColorCount c ℓ i₀ :=
      fun i ↦ hA_eq i i₀
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_n
    exact ⟨partColorCount c ℓ i₀, hsum_n.symm⟩
  · intro hdvd
    let c : (Σ i : Fin p, Fin (n i)) → Fin k := fun v ↦ ⟨v.2.1 % k, Nat.mod_lt _ hk⟩
    refine ⟨c, (isKNBC_iff G).mpr fun v i j ↦ ?_⟩
    have hcount : ∀ r : Fin k,
        colorNeighborCount G c r v = ∑ ℓ ∈ Finset.univ.erase v.1, n ℓ / k := by
      intro r
      rw [colorNeighborCount_eq_card_filter,
        SimpleGraph.neighborFinset_completeMultipartiteGraphFin]
      have hbij : (((Finset.univ.erase v.1).sigma (fun _ ↦ Finset.univ)).filter
          fun u ↦ c u = r).card =
          ((Finset.univ.erase v.1).sigma fun ℓ ↦
            (Finset.univ : Finset (Fin (n ℓ))).filter fun x ↦ x.1 % k = r.1).card := by
        refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
        · rintro ⟨ℓ, x⟩ hx
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, and_true, c,
            Fin.ext_iff] at hx
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hx.1, hx.2⟩
        · rintro ⟨ℓ₁, x₁⟩ _ ⟨ℓ₂, x₂⟩ _ heq
          cases heq
          rfl
        · rintro ⟨ℓ, x⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨⟨ℓ, x⟩, by simp [c, Fin.ext_iff, hx.1, hx.2], rfl⟩
      rw [hbij, Finset.card_sigma]
      exact Finset.sum_congr rfl fun ℓ _ ↦ card_fin_filter_mod_eq hk (hdvd ℓ) r
    rw [hcount i, hcount j]

end CompleteMultipartite

/-! ### Section 3: Circulant Graphs -/

section Circulant

private lemma natCast_ne_zero_of_pos_of_two_mul_lt {n x : ℕ} (hx : 1 ≤ x) (hlt : 2 * x < n) :
    (x : ZMod n) ≠ 0 := by
  have hn : 0 < n := by omega
  intro h0
  have hdvd : n ∣ x := (ZMod.natCast_eq_zero_iff x n).mp h0
  have hle : n ≤ x := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma natCast_add_natCast_ne_zero_of_bounds {n x y : ℕ}
    (hx1 : 1 ≤ x) (hx2 : 2 * x < n) (hy1 : 1 ≤ y) (hy2 : 2 * y < n) :
    (x : ZMod n) + (y : ZMod n) ≠ 0 := by
  intro h0
  rw [← Nat.cast_add] at h0
  have hdvd : n ∣ x + y := (ZMod.natCast_eq_zero_iff (x + y) n).mp h0
  have hle : n ≤ x + y := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma circulantNeighbor_mem_inl {n s : ℕ} {d : Fin s → ℕ}
    (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) (u : ZMod n) (j : Fin s) :
    u + (d j : ZMod n) ∈
      (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).neighborSet u := by
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.circulantGraph_adj]
  refine ⟨?_, Or.inr ⟨j, by ring⟩⟩
  intro h
  have h0 : (d j : ZMod n) = 0 := by
    have := congrArg (· - u) h
    simpa using this.symm
  exact natCast_ne_zero_of_pos_of_two_mul_lt (hbound j).1 (hbound j).2 h0

private lemma circulantNeighbor_mem_inr {n s : ℕ} {d : Fin s → ℕ}
    (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) (u : ZMod n) (j : Fin s) :
    u - (d j : ZMod n) ∈
      (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).neighborSet u := by
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.circulantGraph_adj]
  refine ⟨?_, Or.inl ⟨j, by ring⟩⟩
  intro h
  have h0 : (d j : ZMod n) = 0 := by
    have := congrArg (u - ·) h
    simpa using this.symm
  exact natCast_ne_zero_of_pos_of_two_mul_lt (hbound j).1 (hbound j).2 h0

/-- Explicit bijection between `Fin s ⊕ Fin s` and the neighborhood of `u` in
`SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))` whenever `d` is strictly
increasing with `1 ≤ d j` and `2 * d j < n`. -/
noncomputable def circulantNeighborEquiv {n s : ℕ} {d : Fin s → ℕ} (hd : StrictMono d)
    (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) (u : ZMod n) :
    Fin s ⊕ Fin s ≃
      (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).neighborSet u := by
  let f : Fin s ⊕ Fin s →
      (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).neighborSet u :=
    Sum.elim
      (fun j ↦ ⟨u + (d j : ZMod n), circulantNeighbor_mem_inl hbound u j⟩)
      (fun j ↦ ⟨u - (d j : ZMod n), circulantNeighbor_mem_inr hbound u j⟩)
  have hinj : Function.Injective f := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    rcases x with i | i <;> rcases y with j | j
    · dsimp only [f, Sum.elim_inl] at hval
      have hcast : (d i : ZMod n) = (d j : ZMod n) := add_left_cancel hval
      have hi_lt : d i < n := by have := (hbound i).1; have := (hbound i).2; omega
      have hj_lt : d j < n := by have := (hbound j).1; have := (hbound j).2; omega
      have hval_eq : ((d i : ZMod n)).val = ((d j : ZMod n)).val := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval_eq
      exact congrArg Sum.inl (hd.injective hval_eq)
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hval
      have h0 : (d i : ZMod n) + (d j : ZMod n) = 0 := by
        have := congrArg (· - u + (d j : ZMod n)) hval
        simpa [sub_eq_add_neg, add_assoc] using this
      exact False.elim (natCast_add_natCast_ne_zero_of_bounds
        (hbound i).1 (hbound i).2 (hbound j).1 (hbound j).2 h0)
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hval
      have h0 : (d j : ZMod n) + (d i : ZMod n) = 0 := by
        have := congrArg (· - u + (d i : ZMod n)) hval.symm
        simpa [sub_eq_add_neg, add_assoc] using this
      exact False.elim (natCast_add_natCast_ne_zero_of_bounds
        (hbound j).1 (hbound j).2 (hbound i).1 (hbound i).2 h0)
    · dsimp only [f, Sum.elim_inr] at hval
      have hcast : (d i : ZMod n) = (d j : ZMod n) := by
        have := congrArg (u - ·) hval
        simpa using this
      have hi_lt : d i < n := by have := (hbound i).1; have := (hbound i).2; omega
      have hj_lt : d j < n := by have := (hbound j).1; have := (hbound j).2; omega
      have hval_eq : ((d i : ZMod n)).val = ((d j : ZMod n)).val := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval_eq
      exact congrArg Sum.inr (hd.injective hval_eq)
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.circulantGraph_adj] at hv
    rcases hv.2 with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨Sum.inr j, Subtype.ext ?_⟩
      dsimp only [f, Sum.elim_inr]
      dsimp only at hj
      rw [hj]
      ring
    · refine ⟨Sum.inl j, Subtype.ext ?_⟩
      dsimp only [f, Sum.elim_inl]
      dsimp only at hj
      rw [hj]
      ring
  exact ⟨f, Function.surjInv hsurj, Function.leftInverse_surjInv ⟨hinj, hsurj⟩,
    Function.rightInverse_surjInv hsurj⟩

@[simp]
lemma circulantNeighborEquiv_inl {n s : ℕ} {d : Fin s → ℕ} (hd : StrictMono d)
    (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) (u : ZMod n) (j : Fin s) :
    (circulantNeighborEquiv hd hbound u (.inl j) : ZMod n) = u + (d j : ZMod n) := by
  simp [circulantNeighborEquiv]

@[simp]
lemma circulantNeighborEquiv_inr {n s : ℕ} {d : Fin s → ℕ} (hd : StrictMono d)
    (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) (u : ZMod n) (j : Fin s) :
    (circulantNeighborEquiv hd hbound u (.inr j) : ZMod n) = u - (d j : ZMod n) := by
  simp [circulantNeighborEquiv]

/-- Under `StrictMono d` and `1 ≤ d j`, `2 * d j < n`, the circulant graph on `ZMod n` is
`2 * s`-regular. -/
theorem isRegularOfDegree_circulantGraph_of_strictMono {n s : ℕ} [NeZero n] {d : Fin s → ℕ}
    (hd : StrictMono d) (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) :
    (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).IsRegularOfDegree (2 * s) := by
  classical
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have hcard : Fintype.card
      ((SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).neighborSet u) =
      Fintype.card (Fin s ⊕ Fin s) :=
    Fintype.card_congr (circulantNeighborEquiv hd hbound u).symm
  simpa [Set.ncard_coe_finset, Fintype.card_sum, two_mul] using hcard

private lemma colorNeighborCount_circulantGraph_eq {n s k : ℕ} [NeZero n] {d : Fin s → ℕ}
    (hd : StrictMono d) (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n) (c : ZMod n → Fin k)
    (r : Fin k) (u : ZMod n) :
    colorNeighborCount
        (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))) c r u =
      (Finset.univ.filter fun j : Fin s ↦ c (u + (d j : ZMod n)) = r).card +
        (Finset.univ.filter fun j : Fin s ↦ c (u - (d j : ZMod n)) = r).card := by
  classical
  let e := circulantNeighborEquiv hd hbound u
  rw [colorNeighborCount_eq_card_filter]
  have hsum_card :
      (((SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).neighborFinset u).filter
          fun v ↦ c v = r).card =
        (Finset.univ.filter fun x : Fin s ⊕ Fin s ↦ c (e x).1 = r).card := by
    refine Finset.card_bij (fun v hv ↦ e.symm ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcv : c v = r := (Finset.mem_filter.mp hv).2
      simpa [Equiv.apply_symm_apply] using hcv
    · intro v₁ hv₁ v₂ hv₂ heq
      have heq' := congrArg (fun x ↦ (e x).1) heq
      simpa [Equiv.apply_symm_apply] using heq'
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hadj : (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))).Adj u (e x).1 :=
        (SimpleGraph.mem_neighborSet _ _ _).mp (e x).2
      refine ⟨(e x).1, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hx⟩, ?_⟩
      exact e.symm_apply_apply x
  rw [hsum_card]
  have hdisj :
      (Finset.univ.filter fun x : Fin s ⊕ Fin s ↦ c (e x).1 = r) =
        ((Finset.univ.filter fun j : Fin s ↦ c (u + (d j : ZMod n)) = r).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun j : Fin s ↦ c (u - (d j : ZMod n)) = r).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext x
    rcases x with j | j <;> simp [e]
  rw [hdisj, Finset.card_union_of_disjoint]
  · simp [Finset.card_map]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    cases h

private lemma mod3_preserved_of_dvd {N : ℕ} [NeZero N] (hdvd : 3 ∣ N) {m : ℕ} {u v : ZMod N}
    (h : u - v = ((3 * m : ℕ) : ZMod N) ∨ v - u = ((3 * m : ℕ) : ZMod N)) :
    v.val % 3 = u.val % 3 := by
  have hcast : ∀ (x y : ZMod N), x = y + ((3 * m : ℕ) : ZMod N) →
      x.val % 3 = y.val % 3 := by
    intro x y hxy
    have hx : x.val = (y.val + (3 * m) % N) % N := by
      rw [hxy, ZMod.val_add, ZMod.val_natCast]
    have h1 : x.val % 3 = (y.val + (3 * m) % N) % 3 := by
      rw [hx, Nat.mod_mod_of_dvd _ hdvd]
    have h2 : ((3 * m) % N) % 3 = (3 * m) % 3 := Nat.mod_mod_of_dvd _ hdvd
    rw [h1, Nat.add_mod, h2]
    simp [Nat.mul_mod_right]
  rcases h with huv | hvu
  · exact (hcast u v (by rw [← huv]; ring)).symm
  · exact hcast v u (by rw [← hvu]; ring)

private lemma mod3_preserved_by_63 {m : ℕ} {u v : ZMod 63}
    (h : u - v = ((3 * m : ℕ) : ZMod 63) ∨ v - u = ((3 * m : ℕ) : ZMod 63)) :
    v.val % 3 = u.val % 3 :=
  mod3_preserved_of_dvd (by decide : 3 ∣ 63) h

/-- Formalization note (`\label{circ4k+2}`, `examples_nbc.tex:51-54`): the non-zero condition
`p ≢ 0 (mod 2k+1)` is insufficient when `2k+1` is composite; $C_{63}(3,6,9,12,15,18,21,24,27)$
satisfies all stated hypotheses at $k = 4$, $2k+1 = 9$, $p = 3$, yet admits no $9$-NBC because
the `u.val % 3 = 0` connected component has size `21`, degree `18 > 0`, and `9 ∤ 21`. -/
theorem circulant_odd_noncoprime_counterexample :
    let n := 63
    let k := 4
    let p : ℕ := 3
    let a : Fin (2 * k + 1) → ℕ := fun i ↦ 3 * (i.1 + 1)
    1 ≤ a 0 ∧ StrictMono a ∧ (∀ i, 2 * a i < n) ∧ (2 * k + 1 ∣ n) ∧
      (∀ i : Fin (2 * k),
        (a i.succ : ℤ) - a i.castSucc ≡ p [ZMOD (2 * k + 1 : ℕ)]) ∧
      ¬ ((2 * k + 1) ∣ p) ∧
      ¬ AdmitsKNBC
        (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) (2 * k + 1) := by
  classical
  dsimp only
  let a : Fin (2 * 4 + 1) → ℕ := fun i ↦ 3 * (i.1 + 1)
  have ha1 : 1 ≤ a 0 := by decide
  have ha_mono : StrictMono a := fun i j hij ↦ by
    dsimp only [a]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hij 1) (by decide)
  have ha_lt : ∀ i, 2 * a i < 63 := fun i ↦ by
    dsimp only [a]
    omega
  have ha_step : ∀ i : Fin (2 * 4),
      (a i.succ : ℤ) - a i.castSucc ≡ (3 : ℤ) [ZMOD ((2 * 4 + 1 : ℕ) : ℤ)] := by
    intro i
    dsimp only [a]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    have hdiff : (3 : ℤ) * ((i.1 : ℤ) + 1 + 1) - 3 * ((i.1 : ℤ) + 1) = 3 := by ring
    rw [hdiff]
  refine ⟨ha1, ha_mono, ha_lt, by decide, ha_step, by decide, ?_⟩
  rw [admitsKNBC_iff]
  rintro ⟨c, hc⟩
  rw [isKNBC_iff] at hc
  let G := SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod 63))
  change ∀ v i j, colorNeighborCount G c i v = colorNeighborCount G c j v at hc
  have hbound : ∀ j : Fin 9, 1 ≤ a j ∧ 2 * a j < 63 := fun j ↦ ⟨by dsimp [a]; omega, ha_lt j⟩
  have hG_reg : G.IsRegularOfDegree 18 := by
    simpa [G] using isRegularOfDegree_circulantGraph_of_strictMono ha_mono hbound
  let S : Set (ZMod 63) := {u : ZMod 63 | u.val % 3 = 0}
  let H := G.induce S
  have hclosed : ∀ u v : ZMod 63, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu hadj
    rw [SimpleGraph.circulantGraph_adj] at hadj
    rcases hadj.2 with ⟨j, hj⟩ | ⟨j, hj⟩
    · dsimp only at hj
      have hmod : v.val % 3 = u.val % 3 := mod3_preserved_by_63 (m := j.1 + 1)
        (Or.inl (by simpa [a] using hj.symm))
      exact hmod.trans hu
    · dsimp only at hj
      have hmod : v.val % 3 = u.val % 3 := mod3_preserved_by_63 (m := j.1 + 1)
        (Or.inr (by simpa [a] using hj.symm))
      exact hmod.trans hu
  have hH_nbc : IsKNBC H (c ∘ Subtype.val) := by
    rw [isKNBC_iff]
    intro u i j
    have hcnt : ∀ r : Fin 9,
        colorNeighborCount H (c ∘ Subtype.val) r u = colorNeighborCount G c r u.1 := by
      intro r
      rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro w hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Function.comp_apply] at hw
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, hw.2⟩
      · intro v hv
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
        have hvS : v ∈ S := hclosed u.1 v u.2 hv.1
        exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hv.1, hv.2⟩, rfl⟩
    rw [hcnt i, hcnt j]
    exact hc u.1 i j
  have hH_reg : H.IsRegularOfDegree 18 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hG_reg u.1,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      have hvS : v ∈ S := hclosed u.1 v u.2 hv
      exact ⟨⟨v, hvS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv, rfl⟩
  have hcard_S : Fintype.card S = 21 := by
    have heq : Fintype.card S =
        (Finset.univ.filter fun u : ZMod 63 ↦ u.val % 3 = 0).card := by
      rw [← Set.toFinset_card]
      congr 1
    rw [heq]
    decide
  have hH_admits : AdmitsKNBC H 9 := by
    rw [admitsKNBC_iff]
    exact ⟨_, hH_nbc⟩
  have hdvd : 9 ∣ Fintype.card S :=
    dvd_card_of_regular (by omega : 0 < 18) hH_reg hH_admits
  rw [hcard_S] at hdvd
  omega

/-- Formalization note (`\label{circ4k}`, `examples_nbc.tex:86-89`): the non-zero condition
`p ≢ 0 (mod 2k)` is insufficient when `2k` is composite; $C_{20}(1,3,5,7)$ satisfies all stated
hypotheses at $k = 2$, $2k = 4$, $p = 2$, yet admits no $4$-NBC by bipartition double counting
($8 |V_0 \cap \mathrm{Even}| = 20$). -/
theorem circulant_even_noncoprime_counterexample :
    let n := 20
    let k := 2
    let p : ℕ := 2
    let a : Fin (2 * k) → ℕ := fun i ↦ 2 * i.1 + 1
    1 ≤ a 0 ∧ StrictMono a ∧ (∀ i, 2 * a i < n) ∧ (2 * k ∣ n) ∧
      (∀ i : Fin (2 * k - 1),
        (a i.succ : ℤ) - a i.castSucc ≡ p [ZMOD (2 * k : ℕ)]) ∧
      ¬ ((2 * k) ∣ p) ∧
      ¬ AdmitsKNBC
        (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) (2 * k) := by
  classical
  dsimp only
  let a : Fin (2 * 2) → ℕ := fun i ↦ 2 * i.1 + 1
  have ha1 : 1 ≤ a 0 := by decide
  have ha_mono : StrictMono a := fun i j hij ↦ by
    dsimp only [a]
    omega
  have ha_lt : ∀ i, 2 * a i < 20 := fun i ↦ by
    dsimp only [a]
    omega
  have ha_step : ∀ i : Fin (2 * 2 - 1),
      (a i.succ : ℤ) - a i.castSucc ≡ (2 : ℤ) [ZMOD ((2 * 2 : ℕ) : ℤ)] := by
    intro i
    dsimp only [a]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    have hdiff : (2 : ℤ) * ((i.1 : ℤ) + 1) + 1 - (2 * (i.1 : ℤ) + 1) = 2 := by ring
    rw [hdiff]
  refine ⟨ha1, ha_mono, ha_lt, by decide, ha_step, by decide, ?_⟩
  rw [admitsKNBC_iff]
  rintro ⟨c, hc⟩
  rw [isKNBC_iff] at hc
  let G := SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod 20))
  change ∀ v i j, colorNeighborCount G c i v = colorNeighborCount G c j v at hc
  have hc' : IsKNBC G c := (isKNBC_iff G).mpr hc
  have hbound : ∀ j : Fin 4, 1 ≤ a j ∧ 2 * a j < 20 := fun j ↦ ⟨by dsimp [a]; omega, ha_lt j⟩
  have hG_reg : G.IsRegularOfDegree 8 := by
    simpa [G] using isRegularOfDegree_circulantGraph_of_strictMono ha_mono hbound
  have hcnt0 : ∀ u : ZMod 20, colorNeighborCount G c 0 u = 2 := by
    intro u
    have hm := mul_colorNeighborCount_eq_degree hc' u 0
    rw [hG_reg u] at hm
    omega
  have hbipartite : ∀ u v : ZMod 20, G.Adj u v → (u.val % 2 = 0 ↔ v.val % 2 = 1) := by
    intro u v hadj
    have hdvd2 : 2 ∣ 20 := by decide
    have hstep : ∀ x y : ZMod 20, ∀ m : ℕ, x = y + ((2 * m + 1 : ℕ) : ZMod 20) →
        x.val % 2 = (y.val + 1) % 2 := by
      intro x y m hxy
      have hx : x.val = (y.val + (2 * m + 1) % 20) % 20 := by
        rw [hxy, ZMod.val_add, ZMod.val_natCast]
      have h1 : x.val % 2 = (y.val + (2 * m + 1) % 20) % 2 := by
        rw [hx, Nat.mod_mod_of_dvd _ hdvd2]
      have h2 : ((2 * m + 1) % 20) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ hdvd2]
        omega
      rw [h1, Nat.add_mod, h2]
      omega
    rw [SimpleGraph.circulantGraph_adj] at hadj
    rcases hadj.2 with ⟨j, hj⟩ | ⟨j, hj⟩
    · dsimp only at hj
      have huv : u = v + ((2 * j.1 + 1 : ℕ) : ZMod 20) := by
        rw [add_comm]
        exact eq_add_of_sub_eq (by simpa [a] using hj.symm)
      have hmod := hstep u v j.1 huv
      omega
    · dsimp only at hj
      have hvu : v = u + ((2 * j.1 + 1 : ℕ) : ZMod 20) := by
        rw [add_comm]
        exact eq_add_of_sub_eq (by simpa [a] using hj.symm)
      have hmod := hstep v u j.1 hvu
      omega
  let E0 : Finset (ZMod 20) := Finset.univ.filter fun v ↦ c v = 0 ∧ v.val % 2 = 0
  let O1 : Finset (ZMod 20) := Finset.univ.filter fun u ↦ u.val % 2 = 1
  let P : Finset (ZMod 20 × ZMod 20) := (E0 ×ˢ O1).filter fun p ↦ G.Adj p.1 p.2
  have hP_left : P.card = 8 * E0.card := by
    have hsigma : P.card = (E0.sigma fun v ↦ G.neighborFinset v).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨v, u⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, P] at hp
        exact Finset.mem_sigma.mpr ⟨hp.1.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr hp.2⟩
      · rintro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ heq
        cases heq
        rfl
      · rintro ⟨v, u⟩ hs
        simp only [Finset.mem_sigma, SimpleGraph.mem_neighborFinset] at hs
        have hv0 : v.val % 2 = 0 := (Finset.mem_filter.mp hs.1).2.2
        have hu1 : u.val % 2 = 1 := (hbipartite v u hs.2).mp hv0
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hs.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩, hs.2⟩, rfl⟩
    rw [hsigma, Finset.card_sigma]
    have hconst : ∀ v ∈ E0, (G.neighborFinset v).card = 8 := by
      intro v _
      rw [G.card_neighborFinset_eq_degree, hG_reg v]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP_right : P.card = 20 := by
    have hsigma : P.card =
        (O1.sigma fun u ↦ (G.neighborFinset u).filter fun v ↦ c v = 0).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · rintro ⟨v, u⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, P] at hp
        exact Finset.mem_sigma.mpr ⟨hp.1.2, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hp.2.symm, (Finset.mem_filter.mp hp.1.1).2.1⟩⟩
      · rintro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ heq
        cases heq
        rfl
      · rintro ⟨u, v⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hs
        have hu1 : u.val % 2 = 1 := (Finset.mem_filter.mp hs.1).2
        have hv0 : v.val % 2 = 0 := (hbipartite v u hs.2.1.symm).mpr hu1
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2, hv0⟩, hs.1⟩, hs.2.1.symm⟩, rfl⟩
    rw [hsigma, Finset.card_sigma]
    have hconst : ∀ u ∈ O1, ((G.neighborFinset u).filter fun v ↦ c v = 0).card = 2 := by
      intro u _
      rw [← colorNeighborCount_eq_card_filter, hcnt0 u]
    have hO1_card : O1.card = 10 := by decide
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hO1_card]
  omega

/-- Formalization note (combined circulant theorem, `examples_nbc.tex:114-117`): the literal
statement retains `2 * k` in the modulus (`n ≡ 0 (mod 2k)`, `a_{i+1} - a_i ≡ p (mod 2k)`, and
`p ≢ 0 (mod 2k)`) and omits `gcd(p, k) = 1`; $C_{24}(3,6,9)$ satisfies all stated hypotheses at
$k = 3$, $2k = 6$, $p = 3$, yet admits no $3$-NBC because the `u.val % 3 = 0` connected component
has size `8`, degree `6 > 0`, and `3 ∤ 8`. -/
theorem circulant_combined_noncoprime_counterexample :
    let n := 24
    let k := 3
    let p : ℕ := 3
    let a : Fin 3 → ℕ := fun i ↦ 3 * (i.1 + 1)
    1 ≤ a 0 ∧ StrictMono a ∧ (∀ i, 2 * a i < n) ∧ (2 * k ∣ n) ∧
      (∀ i : Fin (k - 1),
        (a ⟨i.1 + 1, by omega⟩ : ℤ) - a ⟨i.1, by omega⟩ ≡ p [ZMOD (2 * k : ℕ)]) ∧
      ¬ ((2 * k) ∣ p) ∧
      ¬ AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) k := by
  classical
  dsimp only
  let a : Fin 3 → ℕ := fun i ↦ 3 * (i.1 + 1)
  have ha1 : 1 ≤ a 0 := by decide
  have ha_mono : StrictMono a := fun i j hij ↦ by
    dsimp only [a]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hij 1) (by decide)
  have ha_lt : ∀ i, 2 * a i < 24 := fun i ↦ by
    dsimp only [a]
    omega
  have ha_step : ∀ i : Fin (3 - 1),
      (a ⟨i.1 + 1, by omega⟩ : ℤ) - a ⟨i.1, by omega⟩ ≡ (3 : ℤ) [ZMOD ((2 * 3 : ℕ) : ℤ)] := by
    intro i
    dsimp only [a]
    push_cast
    have hdiff : (3 : ℤ) * ((i.1 : ℤ) + 1 + 1) - 3 * ((i.1 : ℤ) + 1) = 3 := by ring
    rw [hdiff]
  refine ⟨ha1, ha_mono, ha_lt, by decide, ha_step, by decide, ?_⟩
  rw [admitsKNBC_iff]
  rintro ⟨c, hc⟩
  rw [isKNBC_iff] at hc
  let G := SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod 24))
  change ∀ v i j, colorNeighborCount G c i v = colorNeighborCount G c j v at hc
  have hbound : ∀ j : Fin 3, 1 ≤ a j ∧ 2 * a j < 24 := fun j ↦ ⟨by dsimp [a]; omega, ha_lt j⟩
  have hG_reg : G.IsRegularOfDegree 6 := by
    simpa [G] using isRegularOfDegree_circulantGraph_of_strictMono ha_mono hbound
  let S : Set (ZMod 24) := {u : ZMod 24 | u.val % 3 = 0}
  let H := G.induce S
  have hclosed : ∀ u v : ZMod 24, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu hadj
    rw [SimpleGraph.circulantGraph_adj] at hadj
    rcases hadj.2 with ⟨j, hj⟩ | ⟨j, hj⟩
    · dsimp only at hj
      have hmod : v.val % 3 = u.val % 3 := mod3_preserved_of_dvd (by decide : 3 ∣ 24)
        (m := j.1 + 1) (Or.inl (by simpa [a] using hj.symm))
      exact hmod.trans hu
    · dsimp only at hj
      have hmod : v.val % 3 = u.val % 3 := mod3_preserved_of_dvd (by decide : 3 ∣ 24)
        (m := j.1 + 1) (Or.inr (by simpa [a] using hj.symm))
      exact hmod.trans hu
  have hH_nbc : IsKNBC H (c ∘ Subtype.val) := by
    rw [isKNBC_iff]
    intro u i j
    have hcnt : ∀ r : Fin 3,
        colorNeighborCount H (c ∘ Subtype.val) r u = colorNeighborCount G c r u.1 := by
      intro r
      rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro w hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Function.comp_apply] at hw
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, hw.2⟩
      · intro v hv
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
        have hvS : v ∈ S := hclosed u.1 v u.2 hv.1
        exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hv.1, hv.2⟩, rfl⟩
    rw [hcnt i, hcnt j]
    exact hc u.1 i j
  have hH_reg : H.IsRegularOfDegree 6 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hG_reg u.1,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      have hvS : v ∈ S := hclosed u.1 v u.2 hv
      exact ⟨⟨v, hvS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv, rfl⟩
  have hcard_S : Fintype.card S = 8 := by
    have heq : Fintype.card S =
        (Finset.univ.filter fun u : ZMod 24 ↦ u.val % 3 = 0).card := by
      rw [← Set.toFinset_card]
      congr 1
    rw [heq]
    decide
  have hH_admits : AdmitsKNBC H 3 := by
    rw [admitsKNBC_iff]
    exact ⟨_, hH_nbc⟩
  have hdvd : 3 ∣ Fintype.card S :=
    dvd_card_of_regular (by omega : 0 < 6) hH_reg hH_admits
  rw [hcard_S] at hdvd
  omega

private lemma castHom_val_eq_iff {n k : ℕ} (hk : 0 < k) (hkn : k ∣ n)
    (u : ZMod n) (r : Fin k) :
    (⟨(ZMod.castHom hkn (ZMod k) u).val,
      @ZMod.val_lt k ⟨hk.ne'⟩ (ZMod.castHom hkn (ZMod k) u)⟩ : Fin k) = r ↔
      ZMod.castHom hkn (ZMod k) u = (r.1 : ZMod k) := by
  have : NeZero k := ⟨hk.ne'⟩
  constructor
  · intro h
    have hv : (ZMod.castHom hkn (ZMod k) u).val = r.1 := congrArg Fin.val h
    rw [← ZMod.natCast_zmod_val (ZMod.castHom hkn (ZMod k) u), hv]
  · intro h
    ext
    dsimp only
    rw [h, ZMod.val_natCast_of_lt r.2]

/-- Sharp repaired circulant arithmetic-progression theorem (`Nat.Coprime p k`): for any `k > 0`
with `k ∣ n` and `Nat.Coprime p k`, if `1 ≤ a 0`, `StrictMono a`, `2 * a i < n`, and
`a (i+1) - a i ≡ p [ZMOD k]`, then `circulantGraph (Set.range fun j ↦ (a j : ZMod n))` admits a
neighborhood-balanced $k$-coloring (witnessed by reduction modulo `k`). -/
theorem admitsKNBC_circulant_coprime {n k p : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ∣ n)
    (hcop : Nat.Coprime p k) {a : Fin k → ℕ} (ha0 : 1 ≤ a ⟨0, hk⟩) (ha_mono : StrictMono a)
    (ha_lt : ∀ i, 2 * a i < n)
    (ha_step : ∀ i : Fin (k - 1),
      (a ⟨i.1 + 1, by omega⟩ : ℤ) - a ⟨i.1, by omega⟩ ≡ p [ZMOD k]) :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) k := by
  have : NeZero k := ⟨hk.ne'⟩
  let π : ZMod n →+* ZMod k := ZMod.castHom hkn (ZMod k)
  let c : ZMod n → Fin k := fun u ↦ ⟨(π u).val, ZMod.val_lt (π u)⟩
  have ha_arith : ∀ m : ℕ, ∀ hm : m < k,
      (a ⟨m, hm⟩ : ZMod k) = (a ⟨0, hk⟩ : ZMod k) + (m : ZMod k) * (p : ZMod k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp
    | succ m ih =>
      intro hm
      have hm0 : m < k := by omega
      have hstep := ha_step ⟨m, by omega⟩
      have hcast : ((a ⟨m + 1, hm⟩ : ℤ) - (a ⟨m, hm0⟩ : ℤ) : ZMod k) = (p : ZMod k) := by
        have := (ZMod.intCast_eq_intCast_iff
          ((a ⟨m + 1, hm⟩ : ℤ) - a ⟨m, hm0⟩) (p : ℤ) k).mpr hstep
        simpa using this
      push_cast at hcast
      have hnext : (a ⟨m + 1, hm⟩ : ZMod k) = (a ⟨m, hm0⟩ : ZMod k) + (p : ZMod k) := by
        rw [← hcast]
        ring
      rw [hnext, ih hm0]
      push_cast
      ring
  have hbij : Function.Bijective (fun j : Fin k ↦ (a j : ZMod k)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    intro j₁ j₂ hj
    dsimp only at hj
    have h1 := ha_arith j₁.1 j₁.2
    have h2 := ha_arith j₂.1 j₂.2
    rw [Fin.eta] at h1 h2
    rw [h1, h2] at hj
    have hmul : (j₁.1 : ZMod k) * (p : ZMod k) = (j₂.1 : ZMod k) * (p : ZMod k) :=
      add_left_cancel hj
    have hp_unit : IsUnit (p : ZMod k) := (ZMod.isUnit_iff_coprime p k).mpr hcop
    have hj_cast : (j₁.1 : ZMod k) = (j₂.1 : ZMod k) := hp_unit.mul_left_inj.mp hmul
    have hv := congrArg ZMod.val hj_cast
    rw [ZMod.val_natCast_of_lt j₁.2, ZMod.val_natCast_of_lt j₂.2] at hv
    exact Fin.ext hv
  have hbound : ∀ j : Fin k, 1 ≤ a j ∧ 2 * a j < n := by
    intro j
    refine ⟨?_, ha_lt j⟩
    by_cases hj0 : j.1 = 0
    · have : j = ⟨0, hk⟩ := Fin.ext hj0
      rwa [this]
    · have hlt : (⟨0, hk⟩ : Fin k) < j := Fin.mk_lt_mk.mpr (by omega)
      exact le_trans ha0 (le_of_lt (ha_mono hlt))
  rw [admitsKNBC_iff]
  refine ⟨c, (isKNBC_iff _).mpr fun u r₁ r₂ ↦ ?_⟩
  have hcount : ∀ r : Fin k,
      colorNeighborCount
          (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) c r u = 2 := by
    intro r
    rw [colorNeighborCount_circulantGraph_eq ha_mono hbound c r u]
    have hplus : (Finset.univ.filter fun j : Fin k ↦ c (u + (a j : ZMod n)) = r).card = 1 := by
      rw [Finset.card_eq_one]
      obtain ⟨j₀, hj₀⟩ := hbij.surjective ((r.1 : ZMod k) - π u)
      dsimp only at hj₀
      refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        rw [castHom_val_eq_iff hk hkn, map_add, map_natCast]
        change π u + (a j₀ : ZMod k) = (r.1 : ZMod k)
        rw [hj₀]
        ring
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hj
        rw [castHom_val_eq_iff hk hkn, map_add, map_natCast] at hj
        apply hbij.injective
        dsimp only
        rw [hj₀, ← hj]
        dsimp only [π]
        ring
    have hminus : (Finset.univ.filter fun j : Fin k ↦ c (u - (a j : ZMod n)) = r).card = 1 := by
      rw [Finset.card_eq_one]
      obtain ⟨j₀, hj₀⟩ := hbij.surjective (π u - (r.1 : ZMod k))
      dsimp only at hj₀
      refine ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        rw [castHom_val_eq_iff hk hkn, map_sub, map_natCast]
        change π u - (a j₀ : ZMod k) = (r.1 : ZMod k)
        rw [hj₀]
        ring
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hj
        rw [castHom_val_eq_iff hk hkn, map_sub, map_natCast] at hj
        apply hbij.injective
        dsimp only
        rw [hj₀, ← hj]
        dsimp only [π]
        ring
    rw [hplus, hminus]
  rw [hcount r₁, hcount r₂]

/-- Repaired Lemma (`\label{circ4k+2}`, `examples_nbc.tex:51-77`): odd-order arithmetic
progression circulant theorem with `Nat.Coprime p (2 * k + 1)`. -/
theorem admitsKNBC_circulant_odd {n k p : ℕ} [NeZero n] (hkn : 2 * k + 1 ∣ n)
    (hcop : Nat.Coprime p (2 * k + 1)) {a : Fin (2 * k + 1) → ℕ}
    (ha0 : 1 ≤ a 0) (ha_mono : StrictMono a) (ha_lt : ∀ i, 2 * a i < n)
    (ha_step : ∀ i : Fin (2 * k),
      (a i.succ : ℤ) - a i.castSucc ≡ p [ZMOD (2 * k + 1 : ℕ)]) :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) (2 * k + 1) :=
  admitsKNBC_circulant_coprime (Nat.succ_pos _) hkn hcop ha0 ha_mono ha_lt ha_step

/-- Repaired Lemma (`\label{circ4k}`, `examples_nbc.tex:86-111`): even-order arithmetic
progression circulant theorem with `Nat.Coprime p (2 * k)`. -/
theorem admitsKNBC_circulant_even {n k p : ℕ} [NeZero n] (hk : 0 < k) (hkn : 2 * k ∣ n)
    (hcop : Nat.Coprime p (2 * k)) {a : Fin (2 * k) → ℕ}
    (ha0 : 1 ≤ a ⟨0, by omega⟩) (ha_mono : StrictMono a) (ha_lt : ∀ i, 2 * a i < n)
    (ha_step : ∀ i : Fin (2 * k - 1),
      (a ⟨i.1 + 1, by omega⟩ : ℤ) - a ⟨i.1, by omega⟩ ≡ p [ZMOD (2 * k : ℕ)]) :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) (2 * k) :=
  admitsKNBC_circulant_coprime (by omega) hkn hcop ha0 ha_mono ha_lt ha_step

/-- Repaired Theorem (`examples_nbc.tex:114-117`): combined arithmetic-progression circulant
theorem for `2 ≤ k` under `Nat.Coprime p k` and modulus `k` (replacing the literal `p ≢ 0` and
modulus `2 * k`). -/
theorem admitsKNBC_circulant_of_arith {n k p : ℕ} [NeZero n] (hk : 2 ≤ k) (hkn : k ∣ n)
    (hcop : Nat.Coprime p k) {a : Fin k → ℕ} (ha0 : 1 ≤ a ⟨0, by omega⟩)
    (ha_mono : StrictMono a) (ha_lt : ∀ i, 2 * a i < n)
    (ha_step : ∀ i : Fin (k - 1),
      (a ⟨i.1 + 1, by omega⟩ : ℤ) - a ⟨i.1, by omega⟩ ≡ p [ZMOD k]) :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j ↦ (a j : ZMod n))) k :=
  admitsKNBC_circulant_coprime (by omega) hkn hcop ha0 ha_mono ha_lt ha_step

/-- Verification of Figure `3nbc_c18.tikz` (`examples_nbc.tex:43-49`, `examples_nbc.tex:66`):
$C_{18}(1, 3, 5)$ admits a neighborhood-balanced $3$-coloring. -/
theorem admitsKNBC_circulant_18_1_3_5 :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j : Fin 3 ↦ ((![1, 3, 5] j : ℕ) :
      ZMod 18))) 3 := by
  refine admitsKNBC_circulant_odd (k := 1) (p := 2) (by decide) (by decide)
    (by decide) ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

/-- Verification of Figure `4nbc_c24.tikz` (`examples_nbc.tex:79-84`, `examples_nbc.tex:100`):
$C_{24}(1, 4, 7, 10)$ admits a neighborhood-balanced $4$-coloring. -/
theorem admitsKNBC_circulant_24_1_4_7_10 :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j : Fin 4 ↦
      ((![1, 4, 7, 10] j : ℕ) : ZMod 24))) 4 := by
  refine admitsKNBC_circulant_even (k := 2) (p := 3) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

/-- Second circulant theorem (`examples_nbc.tex:121-132`): if `0 < k`, `k ∣ n`, `k ∣ s`, and the
strictly increasing generators `d : Fin s → ℕ` satisfy `1 ≤ d j`, `2 * d j < n`, and each residue
class modulo `k` occurs `s / k` times among `d j`, then
`circulantGraph (Set.range fun j ↦ (d j : ZMod n))` admits a neighborhood-balanced $k$-coloring. -/
theorem admitsKNBC_circulant_balanced_residues {n s k : ℕ} [NeZero n] (hk : 0 < k)
    (hkn : k ∣ n) (hks : k ∣ s) {d : Fin s → ℕ} (hd : StrictMono d)
    (hbound : ∀ j, 1 ≤ d j ∧ 2 * d j < n)
    (hbal : ∀ r : Fin k, (Finset.univ.filter fun j ↦ d j % k = r.1).card = s / k) :
    AdmitsKNBC (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))) k := by
  have : NeZero k := ⟨hk.ne'⟩
  let π : ZMod n →+* ZMod k := ZMod.castHom hkn (ZMod k)
  let c : ZMod n → Fin k := fun u ↦ ⟨(π u).val, ZMod.val_lt (π u)⟩
  have hmod_iff : ∀ (j : Fin s) (q : Fin k),
      (d j : ZMod k) = (q.1 : ZMod k) ↔ d j % k = q.1 := by
    intro j q
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt q.2] at hv
    · intro h
      have hv : ((d j : ZMod k)).val = ((q.1 : ZMod k)).val := by
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt q.2, h]
      exact ZMod.val_injective k hv
  rw [admitsKNBC_iff]
  refine ⟨c, (isKNBC_iff _).mpr fun u r₁ r₂ ↦ ?_⟩
  have hcount : ∀ r : Fin k,
      colorNeighborCount
          (SimpleGraph.circulantGraph (Set.range fun j ↦ (d j : ZMod n))) c r u =
        2 * s / k := by
    intro r
    rw [colorNeighborCount_circulantGraph_eq hd hbound c r u]
    let q₁ : Fin k := ⟨((r.1 : ZMod k) - π u).val, ZMod.val_lt _⟩
    let q₂ : Fin k := ⟨(π u - (r.1 : ZMod k)).val, ZMod.val_lt _⟩
    have hq₁ : (q₁.1 : ZMod k) = (r.1 : ZMod k) - π u := ZMod.natCast_zmod_val _
    have hq₂ : (q₂.1 : ZMod k) = π u - (r.1 : ZMod k) := ZMod.natCast_zmod_val _
    have hflt₁ :
        (Finset.univ.filter fun j : Fin s ↦ c (u + (d j : ZMod n)) = r) =
          Finset.univ.filter fun j : Fin s ↦ d j % k = q₁.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      rw [castHom_val_eq_iff hk hkn, map_add, map_natCast, ← hmod_iff j q₁, hq₁]
      constructor
      · intro h; rw [← h]; ring
      · intro h; rw [h]; ring
    have hflt₂ :
        (Finset.univ.filter fun j : Fin s ↦ c (u - (d j : ZMod n)) = r) =
          Finset.univ.filter fun j : Fin s ↦ d j % k = q₂.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      rw [castHom_val_eq_iff hk hkn, map_sub, map_natCast, ← hmod_iff j q₂, hq₂]
      constructor
      · intro h; rw [← h]; ring
      · intro h; rw [h]; ring
    rw [hflt₁, hflt₂, hbal q₁, hbal q₂, ← two_mul, Nat.mul_div_assoc 2 hks]
  rw [hcount r₁, hcount r₂]

end Circulant

end Papers.arxiv_2509_06003
