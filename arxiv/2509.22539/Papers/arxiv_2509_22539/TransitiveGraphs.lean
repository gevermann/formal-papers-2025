module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22539.Defs
public import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Randić Vertex Energy of Vertex-Transitive, Complete, and Cycle Graphs

This module formalizes the vertex-transitive equidistribution property together with Propositions
4.1 and 4.2 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi, *"On Randić energy of a
vertex"* (`arXiv:2509.22539v1`), computing the exact Randić vertex energies $\mathcal{RE}_G(v)$
and total Randić energies $\mathcal{RE}(G)$ under standard Lean axioms:

1. **Vertex-transitive graphs**: equal Randić energy across automorphism orbits and
   $\mathcal{RE}_G(v) = \mathcal{RE}(G) / |V(G)|$.
2. **Complete graphs $K_n$ (Proposition 4.1 & Figure 2)**: $\mathcal{RE}(K_n) = 2$ and
   $\mathcal{RE}_{K_n}(v) = 2 / n$ for $n \ge 2$, together with the $K_5$ (`2 / 5`) and $K_8$
   (`1 / 4`) evaluations of Figure 2.
3. **Cycle graphs $C_n$ (Proposition 4.2)**: $\mathcal{RE}(C_n) = \sum_{k=0}^{n-1} |\cos(2\pi k/n)|$
   and the exact closed forms for $\mathcal{RE}_{C_n}(v)$ in all four residue classes of
   $n \bmod 4$ ($n \ge 3$).

## Main declarations

- **Vertex-transitive graphs**: `randicVertexEnergy_eq_of_iso`, `randicVertexEnergy_eq_of_orbit`.
- **Complete graphs $K_n$**: `randicEnergy_completeGraph`, `randicVertexEnergy_completeGraph`,
  `randicVertexEnergy_completeGraph_fin_five`, `randicVertexEnergy_completeGraph_fin_eight`.
- **Cycle graphs $C_n$**: `randicEnergy_cycleGraph`, `randicVertexEnergy_cycleGraph_eq_div`,
  `randicVertexEnergy_cycleGraph_mod_zero`, `randicVertexEnergy_cycleGraph_mod_one`,
  `randicVertexEnergy_cycleGraph_mod_two`, `randicVertexEnergy_cycleGraph_mod_three`.

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 4 (lines 398–484):
- Vertex-transitive formula (Section 4 opening): `randicVertexEnergy_eq_of_iso`,
  `randicVertexEnergy_eq_of_orbit`.
- Proposition 4.1 & Figure 2: `randicEnergy_completeGraph`, `randicVertexEnergy_completeGraph`,
  `randicVertexEnergy_completeGraph_fin_five`, `randicVertexEnergy_completeGraph_fin_eight`.
- Proposition 4.2: `randicEnergy_cycleGraph`, `randicVertexEnergy_cycleGraph_eq_div`,
  `randicVertexEnergy_cycleGraph_mod_zero`, `randicVertexEnergy_cycleGraph_mod_one`,
  `randicVertexEnergy_cycleGraph_mod_two`, `randicVertexEnergy_cycleGraph_mod_three`.

## Formalization Notes

See `README.md#formalization-notes` regarding Proposition 4.2: the source omits the residue
class $n \equiv 3 \pmod 4$, whose exact formula coincides with $n \equiv 1 \pmod 4$
(`randicVertexEnergy_cycleGraph_mod_three`).
-/

public section

open scoped Matrix Polynomial ComplexConjugate

namespace Papers.arxiv_2509_22539

/-! ### 1. Vertex-Transitive Graphs -/

section VertexTransitive

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices in the same automorphism orbit of `G` have equal Randić vertex energy. -/
theorem randicVertexEnergy_eq_of_iso {u v : V} (h : ∃ e : G ≃g G, e u = v) :
    randicVertexEnergy G u = randicVertexEnergy G v := by
  obtain ⟨e, rfl⟩ := h
  exact (Iso.randicVertexEnergy_eq e u).symm

/-- **Vertex-transitive equidistribution (Section 4)**: if `Aut(G)` acts transitively on `V`,
then every vertex `v` has Randić vertex energy `randicEnergy G / Fintype.card V`. -/
theorem randicVertexEnergy_eq_of_orbit
    (htrans : ∀ u v : V, ∃ e : G ≃g G, e u = v) (v : V) :
    randicVertexEnergy G v = randicEnergy G / (Fintype.card V : ℝ) := by
  have hconst : ∀ u : V, randicVertexEnergy G u = randicVertexEnergy G v :=
    fun u ↦ randicVertexEnergy_eq_of_iso G (htrans u v)
  have hsum : randicEnergy G = (Fintype.card V : ℝ) * randicVertexEnergy G v := by
    rw [← sum_randicVertexEnergy_eq_randicEnergy G]
    simp [hconst]
  have hcard : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
  rw [hsum, mul_div_cancel_left₀ _ hcard]

end VertexTransitive

/-! ### 2. Complete Graphs $K_n$ (Proposition 4.1 & Figure 2) -/

section CompleteGraph

private noncomputable def completeEquipartiteOneIsoTop (V : Type*) [Fintype V] :
    SimpleGraph.completeEquipartiteGraph (Fintype.card V) 1 ≃g (⊤ : SimpleGraph V) where
  toFun x := (Fintype.equivFin V).symm x.1
  invFun v := (Fintype.equivFin V v, 0)
  left_inv x := Prod.ext ((Fintype.equivFin V).apply_symm_apply x.1) (Subsingleton.elim _ _)
  right_inv v := (Fintype.equivFin V).symm_apply_apply v
  map_rel_iff' {x y} := by
    simp [ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Total Randić energy of the complete graph $K_n$ (`2 ≤ Fintype.card V`): $\mathcal{RE}(K_n) = 2$.
-/
theorem randicEnergy_completeGraph {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hV : 2 ≤ Fintype.card V) :
    randicEnergy (⊤ : SimpleGraph V) = 2 := by
  classical
  have hn : 1 ≤ Fintype.card V := by omega
  have hd : (0 : ℝ) < (((Fintype.card V - 1) * 1 : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  rw [← Iso.randicEnergy_eq (completeEquipartiteOneIsoTop V), randicEnergy_def,
    SimpleGraph.weightedEnergy_completeEquipartiteGraph hn le_rfl SimpleGraph.randicWeight,
    SimpleGraph.randicWeight_self hd.le, abs_of_pos (one_div_pos.mpr hd)]
  simp only [mul_one, Nat.cast_one]
  have hne : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

/-- In the complete graph $K_n$ with $n \ge 2$ vertices, every vertex has Randić vertex energy
$\mathcal{RE}_{K_n}(v) = 2 / n$. -/
theorem randicVertexEnergy_completeGraph {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hV : 2 ≤ Fintype.card V) (v : V) :
    randicVertexEnergy (⊤ : SimpleGraph V) v = 2 / (Fintype.card V : ℝ) := by
  rw [randicVertexEnergy_eq_of_orbit (⊤ : SimpleGraph V) (fun u w ↦ ?_) v,
    randicEnergy_completeGraph hV]
  refine ⟨⟨Equiv.swap u w, ?_⟩, Equiv.swap_apply_left u w⟩
  intro a b
  simp

/-- Figure 2 ($K_5$): every vertex of $K_5$ has Randić vertex energy `2 / 5` (`0.400`). -/
theorem randicVertexEnergy_completeGraph_fin_five (v : Fin 5) :
    randicVertexEnergy (⊤ : SimpleGraph (Fin 5)) v = 2 / 5 := by
  simpa using randicVertexEnergy_completeGraph (V := Fin 5) (by decide) v

/-- Figure 2 ($K_8$): every vertex of $K_8$ has Randić vertex energy `1 / 4` (`0.250`). -/
theorem randicVertexEnergy_completeGraph_fin_eight (v : Fin 8) :
    randicVertexEnergy (⊤ : SimpleGraph (Fin 8)) v = 1 / 4 := by
  rw [randicVertexEnergy_completeGraph (V := Fin 8) (by decide) v]
  norm_num

end CompleteGraph

/-! ### 3. Cycle Graphs $C_n$ (Proposition 4.2) -/

section CycleGraph

private noncomputable def cycleFourierBasis (n : ℕ) (j k : Fin n) : ℂ :=
  (1 / (Real.sqrt (n : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ))

private lemma sum_rootsOfUnity_fin (n : ℕ) (hn : 1 ≤ n) (d : ℤ) :
    (∑ j : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (d : ℂ)) / (n : ℂ))) =
      if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (d : ℂ)) / (n : ℂ)) = ζ ^ j.val := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      push_cast
      field_simp [hn0]
    simp [hζ1]
  · have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨d, ?_⟩
      field_simp [hn0]
    have hζne : ζ ≠ 1 := by
      rw [ne_eq, Complex.exp_eq_one_iff]
      rintro ⟨q, hq⟩
      have hmul : (2 * Real.pi * Complex.I) * (d : ℂ) =
          (2 * Real.pi * Complex.I) * ((q : ℂ) * (n : ℂ)) := by
        calc
          (2 * Real.pi * Complex.I) * (d : ℂ)
              = (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ)) * (n : ℂ) := by
                field_simp [hn0]
          _ = ((q : ℂ) * (2 * Real.pi * Complex.I)) * (n : ℂ) := by rw [hq]
          _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (n : ℂ)) := by ring
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdq : (d : ℂ) = ((n : ℤ) * q : ℤ) := by
        push_cast
        exact mul_left_cancel₀ h2piI (by simpa [mul_comm] using hmul)
      exact hdvd ⟨q, Int.cast_injective hdq⟩
    have hgeom := geom_sum_mul ζ n
    rw [hζn, sub_self, mul_eq_zero] at hgeom
    exact hgeom.resolve_right (sub_ne_zero.mpr hζne)

private lemma cycleFourierBasis_conjTranspose_mul_self (n : ℕ) (hn : 1 ≤ n) :
    (Matrix.of (cycleFourierBasis n))ᴴ * Matrix.of (cycleFourierBasis n) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, cycleFourierBasis,
    Matrix.one_apply]
  have hconj : ∀ j : Fin n,
      star ((1 / (Real.sqrt (n : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₁.val : ℂ)) / (n : ℂ))) *
      ((1 / (Real.sqrt (n : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₂.val : ℂ)) / (n : ℂ))) =
      (1 / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((j.val : ℂ) * (((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℂ)) / (n : ℂ)) := by
    intro j
    have h1 : star (1 / (Real.sqrt (n : ℝ) : ℂ)) = 1 / (Real.sqrt (n : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [star_mul', h1]
    simp only [Complex.star_def, ← Complex.exp_conj]
    have harg :
        (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₁.val : ℂ)) / (n : ℂ)) +
          2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₂.val : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I *
          ((j.val : ℂ) * (((k₂.val : ℤ) - (k₁.val : ℤ) : ℤ) : ℂ)) / (n : ℂ) := by
      have hre1 :
          (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₁.val : ℂ)) / (n : ℂ)) =
          -(2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₁.val : ℂ)) / (n : ℂ)) := by
        have hnat (m : ℕ) : (starRingEnd ℂ) (m : ℂ) = (m : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.conj_ofReal]
        simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, hnat, map_ofNat]
        ring
      rw [hre1]
      push_cast
      ring
    calc
      (1 / (Real.sqrt (n : ℝ) : ℂ)) *
          Complex.exp
            ((starRingEnd ℂ) (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₁.val : ℂ)) / (n : ℂ))) *
          ((1 / (Real.sqrt (n : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₂.val : ℂ)) / (n : ℂ)))
          = ((1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ))) *
              (Complex.exp
                  ((starRingEnd ℂ)
                    (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₁.val : ℂ)) / (n : ℂ))) *
                Complex.exp
                  (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k₂.val : ℂ)) / (n : ℂ))) := by
            ring
      _ = (1 / (n : ℂ)) * Complex.exp _ := by
            rw [← Complex.exp_add, harg, one_div_mul_one_div, hsqrt]
  simp_rw [hconj]
  rw [← Finset.mul_sum, sum_rootsOfUnity_fin n hn ((k₂.val : ℤ) - (k₁.val : ℤ))]
  have hdvd_iff : (n : ℤ) ∣ ((k₂.val : ℤ) - (k₁.val : ℤ)) ↔ k₁ = k₂ := by
    constructor
    · intro hdvd
      have hk1 : (k₁.val : ℤ) < n := Int.ofNat_lt.mpr k₁.isLt
      have hk2 : (k₂.val : ℤ) < n := Int.ofNat_lt.mpr k₂.isLt
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  by_cases h12 : k₁ = k₂
  · subst h12
    simp [inv_mul_cancel₀ hnc]
  · simp [h12, mt hdvd_iff.mp h12]

private lemma cycleGraph_adj_iff_add_or_sub {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j u : Fin n) :
    (SimpleGraph.cycleGraph n).Adj j u ↔ u = j + 1 ∨ u = j - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_adj]
  constructor
  · rintro (h | h)
    · right
      exact eq_sub_of_add_eq (add_comm u 1 ▸ (eq_add_of_sub_eq h).symm)
    · left
      exact (eq_add_of_sub_eq h).trans (add_comm 1 j)
  · rintro (rfl | rfl)
    · right
      simp
    · left
      simp

private lemma cycleFourierBasis_exp_shift (n : ℕ) (hn : 1 ≤ n) (k : Fin n) (a b : ℤ)
    (hab : (n : ℤ) ∣ (a - b)) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (k.val : ℂ)) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((b : ℂ) * (k.val : ℂ)) / (n : ℂ)) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨q, hq⟩ := hab
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q * (k.val : ℤ), ?_⟩
  have ha : (a : ℂ) = (b : ℂ) + (n : ℂ) * (q : ℂ) := by
    exact_mod_cast (show a = b + (n : ℤ) * q by omega)
  rw [ha]
  push_cast
  field_simp [hnc]

private lemma cycleFourierBasis_mulVec (n : ℕ) (hn : 3 ≤ n) (k : Fin n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℂ) *ᵥ (fun j ↦ cycleFourierBasis n j k) =
      ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) •
        (fun j ↦ cycleFourierBasis n j k) := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  have hne_pm : j + (1 : Fin n) ≠ j - (1 : Fin n) := by
    intro h
    have h2 : (1 : Fin n) + 1 = 0 := by
      calc
        (1 : Fin n) + 1 = (j + 1) - (j - 1) := by abel
        _ = 0 := sub_eq_zero.mpr h
    have hval : ((1 : Fin n) + 1).val = (0 : Fin n).val := congrArg Fin.val h2
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
  have hsum :
      (∑ u : Fin n,
        (if (SimpleGraph.cycleGraph n).Adj j u then (1 : ℂ) else 0) * cycleFourierBasis n u k) =
      cycleFourierBasis n (j + 1) k + cycleFourierBasis n (j - 1) k := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j + 1, j - 1} : Finset (Fin n)))]
    · rw [Finset.sum_pair hne_pm]
      simp [cycleGraph_adj_iff_add_or_sub hn]
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hnadj : ¬ (SimpleGraph.cycleGraph n).Adj j u := by
        rw [cycleGraph_adj_iff_add_or_sub hn]
        exact fun h ↦ h.elim hu.1 hu.2
      simp [hnadj]
  rw [hsum]
  have hplus : ((j + (1 : Fin n)).val : ℤ) ≡ (j.val : ℤ) + 1 [ZMOD n] := by
    have hval : (j + (1 : Fin n)).val = (j.val + 1) % n := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [Int.ModEq, hval, Int.natCast_mod, Int.natCast_add, Int.natCast_one, Int.emod_emod]
  have hminus : ((j - (1 : Fin n)).val : ℤ) ≡ (j.val : ℤ) - 1 [ZMOD n] := by
    have hadd : (j - (1 : Fin n)) + 1 = j := sub_add_cancel j 1
    have hval : ((j - (1 : Fin n)).val + 1) % n = j.val := by
      have h := congrArg Fin.val hadd
      have h1v : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
      rw [Fin.val_add, h1v] at h
      exact h
    have hmod1 : ((j - (1 : Fin n)).val : ℤ) + 1 ≡ (j.val : ℤ) [ZMOD n] := by
      rw [Int.ModEq, ← hval, Int.natCast_mod, Int.natCast_add, Int.natCast_one, Int.emod_emod]
    simpa [add_assoc, ← sub_eq_add_neg] using Int.ModEq.add_right (-1) hmod1
  have hexp_plus :
      Complex.exp
        (2 * Real.pi * Complex.I * (((j + (1 : Fin n)).val : ℂ) * (k.val : ℂ)) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) := by
    rw [← Int.cast_natCast (j + (1 : Fin n)).val,
      cycleFourierBasis_exp_shift n hn1 k _ ((j.val : ℤ) + 1) (Int.ModEq.dvd hplus.symm),
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp_minus :
      Complex.exp
        (2 * Real.pi * Complex.I * (((j - (1 : Fin n)).val : ℂ) * (k.val : ℂ)) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))) := by
    rw [← Int.cast_natCast (j - (1 : Fin n)).val,
      cycleFourierBasis_exp_shift n hn1 k _ ((j.val : ℤ) - 1) (Int.ModEq.dvd hminus.symm),
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcos :
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) +
        Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))) =
      ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
    have harg : 2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  simp only [cycleFourierBasis]
  rw [hexp_plus, hexp_minus]
  calc
    (1 / (Real.sqrt (n : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))) +
      (1 / (Real.sqrt (n : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))))
        = (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)) +
            Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ)))) *
            ((1 / (Real.sqrt (n : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ))) := by
          ring
    _ = ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          ((1 / (Real.sqrt (n : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ))) := by
          rw [hcos]

private lemma charpoly_adjMatrix_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly =
      ∏ k : Fin n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))) := by
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of (cycleFourierBasis n)
  let lam : Fin n → ℝ := fun k ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
  have hUhU : Uᴴ * U = 1 := cycleFourierBasis_conjTranspose_mul_self n (by omega)
  have hUUh : U * Uᴴ = 1 := mul_eq_one_comm.mp hUhU
  have hAU : ((SimpleGraph.cycleGraph n).adjMatrix ℂ) * U =
      U * Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
    ext j k
    have hcol := congrFun (cycleFourierBasis_mulVec n hn k) j
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at hcol
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [U, lam, SimpleGraph.adjMatrix_apply, Matrix.of_apply]
    rw [hcol, mul_comm]
  have hdiag : Uᴴ * ((SimpleGraph.cycleGraph n).adjMatrix ℂ) * U =
      Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
    rw [Matrix.mul_assoc, hAU, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  have hcpC : ((SimpleGraph.cycleGraph n).adjMatrix ℂ).charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k : ℂ)) := by
    calc
      ((SimpleGraph.cycleGraph n).adjMatrix ℂ).charpoly
          = (U * (Uᴴ * ((SimpleGraph.cycleGraph n).adjMatrix ℂ))).charpoly := by
              rw [← Matrix.mul_assoc, hUUh, Matrix.one_mul]
      _ = ((Uᴴ * ((SimpleGraph.cycleGraph n).adjMatrix ℂ)) * U).charpoly :=
              (Matrix.charpoly_mul_comm (Uᴴ * ((SimpleGraph.cycleGraph n).adjMatrix ℂ)) U).symm
      _ = (Matrix.diagonal (fun k ↦ (lam k : ℂ))).charpoly := by rw [hdiag]
      _ = ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k : ℂ)) :=
              Matrix.charpoly_diagonal (fun k ↦ (lam k : ℂ))
  have hadj : ((SimpleGraph.cycleGraph n).adjMatrix ℝ).map (algebraMap ℝ ℂ) =
      (SimpleGraph.cycleGraph n).adjMatrix ℂ := by
    ext i j
    by_cases h : (SimpleGraph.cycleGraph n).Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  have hmap_lhs : (((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k : ℂ)) := by
    rw [← Matrix.charpoly_map ((SimpleGraph.cycleGraph n).adjMatrix ℝ) (algebraMap ℝ ℂ), hadj, hcpC]
  have hmap_rhs :
      (∏ k : Fin n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))))).map
          (algebraMap ℝ ℂ) =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k : ℂ)) := by
    rw [Polynomial.map_prod]
    simp [lam, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hmap : (((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly).map (algebraMap ℝ ℂ) =
      (∏ k : Fin n,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))))).map
          (algebraMap ℝ ℂ) :=
    hmap_lhs.trans hmap_rhs.symm
  exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective hmap

/-- Total Randić energy of the cycle graph $C_n$ (`3 ≤ n`):
$\mathcal{RE}(C_n) = \sum_{k=0}^{n-1} |\cos(2\pi k / n)|$. -/
theorem randicEnergy_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    randicEnergy (SimpleGraph.cycleGraph n) =
      ∑ k : Fin n, |Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))| := by
  let lam : Fin n → ℝ := fun k ↦ 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
  have hreg : (SimpleGraph.cycleGraph n).IsRegularOfDegree 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
  have hcp : ((SimpleGraph.cycleGraph n).adjMatrix ℝ).charpoly =
      ∏ k : Fin n, (Polynomial.X + Polynomial.C (-lam k)) ^ 1 := by
    rw [charpoly_adjMatrix_cycleGraph n hn]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_one, map_neg, ← sub_eq_add_neg]
  have henergy : (SimpleGraph.cycleGraph n).energy =
      ∑ k : Fin n, |lam k| := by
    rw [(SimpleGraph.cycleGraph n).energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hcp,
      Matrix.sum_abs_roots_prod_X_add_C_pow]
    simp
  rw [randicEnergy_def,
    (SimpleGraph.cycleGraph n).weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree
      SimpleGraph.randicWeight hreg,
    SimpleGraph.randicWeight_self (by norm_num), abs_of_pos (by norm_num), henergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [lam, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Vertex-transitivity equidistribution for $C_n$ (`3 ≤ n`): every vertex has Randić vertex
energy $\frac{1}{n} \sum_{k=0}^{n-1} |\cos(2\pi k / n)|$. -/
theorem randicVertexEnergy_cycleGraph_eq_div {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    randicVertexEnergy (SimpleGraph.cycleGraph n) v =
      (∑ k : Fin n, |Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))|) / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  rw [randicVertexEnergy_eq_of_orbit (SimpleGraph.cycleGraph n) (fun u w ↦ ?_) v,
    randicEnergy_cycleGraph hn, Fintype.card_fin]
  refine ⟨⟨Equiv.addRight (w - u), ?_⟩, add_sub_cancel u w⟩
  intro a b
  have h1 : b + (w - u) = a + (w - u) + 1 ↔ b = a + 1 := by
    rw [add_right_comm a (w - u) 1, add_left_inj]
  have h2 : b + (w - u) = a + (w - u) - 1 ↔ b = a - 1 := by
    rw [add_sub_right_comm a (w - u) 1, add_left_inj]
  simp only [cycleGraph_adj_iff_add_or_sub hn, Equiv.coe_addRight, h1, h2]

private lemma sum_cos_cycle_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    (∑ k : Fin n, Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) n]
  have hrewrite :
      (∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) =
        ∑ k ∈ Finset.range n, Real.cos ((2 * Real.pi / (n : ℝ)) * (k : ℝ) + 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  rw [hrewrite, Real.sum_cos n (fun z hz ↦ ?_) 0]
  · have hsin : Real.sin ((n : ℝ) * (2 * Real.pi / (n : ℝ)) / 2) = 0 := by
      have harg : (n : ℝ) * (2 * Real.pi / (n : ℝ)) / 2 = Real.pi := by
        field_simp [hn0]
      rw [harg, Real.sin_pi]
    rw [hsin]
    simp
  · have hmul : (2 * Real.pi) * 1 = (2 * Real.pi) * ((z : ℝ) * (n : ℝ)) := by
      calc
        (2 * Real.pi) * 1 = (2 * Real.pi / (n : ℝ)) * (n : ℝ) := by field_simp [hn0]
        _ = ((z : ℝ) * (2 * Real.pi)) * (n : ℝ) := by rw [hz]
        _ = (2 * Real.pi) * ((z : ℝ) * (n : ℝ)) := by ring
    have hzn : (1 : ℝ) = (z : ℝ) * (n : ℝ) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) hmul
    have hzn_int : (1 : ℤ) = z * (n : ℤ) := by exact_mod_cast hzn
    have hn_z : (3 : ℤ) ≤ n := by omega
    rcases le_or_gt z 0 with hz0 | hz1 <;> nlinarith

private lemma sum_abs_cos_cycle_eq {n : ℕ} (hn : 3 ≤ n) :
    (∑ k : Fin n, |Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))|) =
      2 * Real.sin (((2 * (n / 4) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
        Real.sin (Real.pi / (n : ℝ)) := by
  let m : ℕ := n / 4
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos hpi_pos (Nat.cast_pos.mpr (by omega))) ?_
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    nlinarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  let idx : ℕ → Fin n := fun j ↦ ⟨(n - m + j) % n, Nat.mod_lt _ (by omega)⟩
  have hinj : ∀ j₁ ∈ Finset.range (2 * m + 1), ∀ j₂ ∈ Finset.range (2 * m + 1),
      idx j₁ = idx j₂ → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hval : (n - m + j₁) % n = (n - m + j₂) % n := congrArg Fin.val heq
    have hm_le : 4 * m ≤ n := Nat.mul_div_le n 4
    have hmod_iff := Nat.modEq_iff_dvd (a := n - m + j₁) (b := n - m + j₂) (n := n)
    obtain ⟨q, hq⟩ := hmod_iff.mp hval
    have hn_z : (0 : ℤ) < n := by omega
    have hj1_z : (j₁ : ℤ) < 2 * (m : ℤ) + 1 := by omega
    have hj2_z : (j₂ : ℤ) < 2 * (m : ℤ) + 1 := by omega
    have hm_z : 4 * (m : ℤ) ≤ n := by omega
    have hdiff : ((n - m + j₂ : ℕ) : ℤ) - ((n - m + j₁ : ℕ) : ℤ) = (j₂ : ℤ) - (j₁ : ℤ) := by
      push_cast
      ring
    rw [hdiff] at hq
    have hq0 : q = 0 := by nlinarith
    subst hq0
    omega
  let S : Finset (Fin n) := (Finset.range (2 * m + 1)).image idx
  have hS_sum :
      (∑ k ∈ S, Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) =
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) / Real.sin (Real.pi / (n : ℝ)) := by
    rw [Finset.sum_image hinj]
    have hterm : ∀ j ∈ Finset.range (2 * m + 1),
        Real.cos (2 * Real.pi * ((idx j).val : ℝ) / (n : ℝ)) =
          Real.cos ((2 * Real.pi / (n : ℝ)) * (j : ℝ) + (-(2 * Real.pi * (m : ℝ) / (n : ℝ)))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hm_le : 4 * m ≤ n := Nat.mul_div_le n 4
      by_cases hlt : j < m
      · have hmod : (n - m + j) % n = n - m + j := Nat.mod_eq_of_lt (by omega)
        have hcast : (((idx j).val : ℝ)) = (n : ℝ) - (m : ℝ) + (j : ℝ) := by
          simp only [idx, hmod]
          rw [Nat.cast_add, Nat.cast_sub (by omega : m ≤ n)]
        have harg : 2 * Real.pi * ((idx j).val : ℝ) / (n : ℝ) =
            ((2 * Real.pi / (n : ℝ)) * (j : ℝ) + (-(2 * Real.pi * (m : ℝ) / (n : ℝ)))) +
              2 * Real.pi := by
          rw [hcast]
          field_simp [hn0]
          ring
        rw [harg, Real.cos_add_two_pi]
      · have hmod : (n - m + j) % n = j - m := by
          have : n - m + j = n + (j - m) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hcast : (((idx j).val : ℝ)) = (j : ℝ) - (m : ℝ) := by
          simp only [idx, hmod]
          rw [Nat.cast_sub (by omega : m ≤ j)]
        rw [hcast]
        congr 1
        field_simp [hn0]
        ring
    rw [Finset.sum_congr rfl hterm, Real.sum_cos (2 * m + 1) (fun z hz ↦ ?_) _]
    · have ha2 : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
      have hcos0 : Real.cos ((((2 * m + 1 : ℕ) : ℝ) - 1) * (2 * Real.pi / (n : ℝ)) / 2 +
          (-(2 * Real.pi * (m : ℝ) / (n : ℝ)))) = 1 := by
        have harg : (((2 * m + 1 : ℕ) : ℝ) - 1) * (2 * Real.pi / (n : ℝ)) / 2 +
            (-(2 * Real.pi * (m : ℝ) / (n : ℝ))) = 0 := by
          push_cast
          field_simp [hn0]
          ring
        rw [harg, Real.cos_zero]
      rw [ha2, hcos0, mul_one]
      congr 2
      push_cast
      ring
    · have hmul : (2 * Real.pi) * 1 = (2 * Real.pi) * ((z : ℝ) * (n : ℝ)) := by
        calc
          (2 * Real.pi) * 1 = (2 * Real.pi / (n : ℝ)) * (n : ℝ) := by field_simp [hn0]
          _ = ((z : ℝ) * (2 * Real.pi)) * (n : ℝ) := by rw [hz]
          _ = (2 * Real.pi) * ((z : ℝ) * (n : ℝ)) := by ring
      have hzn : (1 : ℝ) = (z : ℝ) * (n : ℝ) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul
      have hzn_int : (1 : ℤ) = z * (n : ℤ) := by exact_mod_cast hzn
      have hn_z : (3 : ℤ) ≤ n := by omega
      rcases le_or_gt z 0 with hz0 | hz1 <;> nlinarith
  have hsign : ∀ k : Fin n,
      |Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))| =
        if k ∈ S then Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
        else -Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
    intro k
    have hm_le : 4 * m ≤ n := Nat.mul_div_le n 4
    have hm_lt : n < 4 * m + 4 := by omega
    split_ifs with hkS
    · rw [abs_of_nonneg]
      rcases Finset.mem_image.mp hkS with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      by_cases hlt : j < m
      · have hmod : (n - m + j) % n = n - m + j := Nat.mod_eq_of_lt (by omega)
        have hcast : (((idx j).val : ℝ)) = (n : ℝ) - (m : ℝ) + (j : ℝ) := by
          simp only [idx, hmod]; rw [Nat.cast_add, Nat.cast_sub (by omega : m ≤ n)]
        have harg : 2 * Real.pi * ((idx j).val : ℝ) / (n : ℝ) =
            (2 * Real.pi * ((j : ℝ) - (m : ℝ)) / (n : ℝ)) + 2 * Real.pi := by
          rw [hcast]; field_simp [hn0]; ring
        rw [harg, Real.cos_add_two_pi]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
          have : (4 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith
        · rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j ≤ m)
          have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          nlinarith
      · have hmod : (n - m + j) % n = j - m := by
          have : n - m + j = n + (j - m) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hcast : (((idx j).val : ℝ)) = (j : ℝ) - (m : ℝ) := by
          simp only [idx, hmod]; rw [Nat.cast_sub (by omega : m ≤ j)]
        rw [hcast]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
          have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : m ≤ j)
          have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          nlinarith
        · rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          have : (j : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * m)
          have : (4 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
          nlinarith
    · rw [abs_of_nonpos]
      have hrange : m + 1 ≤ k.val ∧ k.val ≤ n - m - 1 := by
        by_contra hnot
        have hcases : k.val ≤ m ∨ n - m ≤ k.val := by omega
        rcases hcases with hk1 | hk2
        · refine hkS (Finset.mem_image.mpr ⟨m + k.val, Finset.mem_range.mpr (by omega), ?_⟩)
          apply Fin.ext
          have : n - m + (m + k.val) = n + k.val := by omega
          simp [idx, this, Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
        · refine hkS (Finset.mem_image.mpr ⟨k.val - (n - m), Finset.mem_range.mpr (by omega), ?_⟩)
          apply Fin.ext
          have : n - m + (k.val - (n - m)) = k.val := by omega
          simp [idx, this, Nat.mod_eq_of_lt k.isLt]
      refine (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_).le
      · rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        have : (n : ℝ) < (4 * m + 4 : ℝ) := by exact_mod_cast hm_lt
        have : (m + 1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hrange.1
        nlinarith
      · rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
        have : (n : ℝ) < (4 * m + 4 : ℝ) := by exact_mod_cast hm_lt
        have hk_le : (k.val : ℝ) ≤ ((n - m - 1 : ℕ) : ℝ) := by exact_mod_cast hrange.2
        have hsub_cast : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        nlinarith
  simp_rw [hsign]
  have hsplit :
      (∑ k : Fin n,
        if k ∈ S then Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
        else -Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) =
      2 * (∑ k ∈ S, Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) -
        (∑ k : Fin n, Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) := by
    have htotal := Finset.sum_ite_mem Finset.univ S
      (fun k : Fin n ↦ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
    have hcompl := Finset.sum_ite_mem Finset.univ Sᶜ
      (fun k : Fin n ↦ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
    simp only [Finset.univ_inter] at htotal hcompl
    have hpart := Finset.sum_add_sum_compl S
      (fun k : Fin n ↦ Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
    have hite :
        (∑ k : Fin n,
          if k ∈ S then Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
          else -Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) =
        (∑ k ∈ S, Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) -
          (∑ k ∈ Sᶜ, Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) := by
      have : ∀ k : Fin n,
          (if k ∈ S then Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
          else -Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) =
          (if k ∈ S then Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) else 0) -
          (if k ∈ Sᶜ then Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) else 0) := by
        intro k
        by_cases hk : k ∈ S <;> simp [hk]
      simp_rw [this, Finset.sum_sub_distrib]
      rw [← htotal, ← hcompl]
    linarith
  rw [hsplit, sum_cos_cycle_eq_zero hn, sub_zero, hS_sum]
  ring

/-- For $n \ge 3$ with $n \equiv 0 \pmod 4$, every vertex of $C_n$ has Randić vertex energy
$\frac{2\cos(\pi/n)}{n\sin(\pi/n)}$. -/
theorem randicVertexEnergy_cycleGraph_mod_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0)
    (v : Fin n) :
    randicVertexEnergy (SimpleGraph.cycleGraph n) v =
      2 * Real.cos (Real.pi / (n : ℝ)) / ((n : ℝ) * Real.sin (Real.pi / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((n / 4 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show n = 4 * (n / 4) by omega)
  have harg : (((2 * (n / 4) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.pi / 2 + Real.pi / (n : ℝ) := by
    push_cast
    rw [hdiv]
    field_simp [hn0, hm0]
    ring
  rw [randicVertexEnergy_cycleGraph_eq_div hn v, sum_abs_cos_cycle_eq hn, harg,
    add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
  ring

/-- For $n \ge 3$ with $n \equiv 1 \pmod 4$, every vertex of $C_n$ has Randić vertex energy
$\frac{1}{n\sin(\pi/(2n))}$. -/
theorem randicVertexEnergy_cycleGraph_mod_one {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 1)
    (v : Fin n) :
    randicVertexEnergy (SimpleGraph.cycleGraph n) v =
      1 / ((n : ℝ) * Real.sin (Real.pi / (2 * (n : ℝ)))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n = 4 * (n / 4) + 1 by omega)
  have harg : (((2 * (n / 4) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.pi / 2 + Real.pi / (2 * (n : ℝ)) := by
    push_cast
    rw [hdiv]
    field_simp [hn0]
    ring
  have hdouble : Real.sin (Real.pi / (n : ℝ)) =
      2 * Real.sin (Real.pi / (2 * (n : ℝ))) * Real.cos (Real.pi / (2 * (n : ℝ))) := by
    have : Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * (n : ℝ))) := by field_simp [hn0]
    rw [this, Real.sin_two_mul]
  have hcos_ne : Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [div_pos Real.pi_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega : 0 < n))),
        Real.pi_pos]
    · rw [div_lt_div_iff₀ (mul_pos two_pos (Nat.cast_pos.mpr (by omega : 0 < n))) two_pos]
      nlinarith [Real.pi_pos, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rw [randicVertexEnergy_cycleGraph_eq_div hn v, sum_abs_cos_cycle_eq hn, harg,
    add_comm (Real.pi / 2), Real.sin_add_pi_div_two, hdouble]
  field_simp [hn0, hcos_ne]

/-- For $n \ge 3$ with $n \equiv 2 \pmod 4$, every vertex of $C_n$ has Randić vertex energy
$\frac{2}{n\sin(\pi/n)}$. -/
theorem randicVertexEnergy_cycleGraph_mod_two {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 2)
    (v : Fin n) :
    randicVertexEnergy (SimpleGraph.cycleGraph n) v =
      2 / ((n : ℝ) * Real.sin (Real.pi / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show n = 4 * (n / 4) + 2 by omega)
  have harg : (((2 * (n / 4) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) = Real.pi / 2 := by
    push_cast
    rw [hdiv]
    field_simp [hn0]
    ring
  rw [randicVertexEnergy_cycleGraph_eq_div hn v, sum_abs_cos_cycle_eq hn, harg,
    Real.sin_pi_div_two]
  ring

/-- For $n \ge 3$ with $n \equiv 3 \pmod 4$, every vertex of $C_n$ has Randić vertex energy
$\frac{1}{n\sin(\pi/(2n))}$. -/
theorem randicVertexEnergy_cycleGraph_mod_three {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 3)
    (v : Fin n) :
    randicVertexEnergy (SimpleGraph.cycleGraph n) v =
      1 / ((n : ℝ) * Real.sin (Real.pi / (2 * (n : ℝ)))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show n = 4 * (n / 4) + 3 by omega)
  have harg : (((2 * (n / 4) + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.pi / 2 - Real.pi / (2 * (n : ℝ)) := by
    push_cast
    rw [hdiv]
    field_simp [hn0]
    ring
  have hdouble : Real.sin (Real.pi / (n : ℝ)) =
      2 * Real.sin (Real.pi / (2 * (n : ℝ))) * Real.cos (Real.pi / (2 * (n : ℝ))) := by
    have : Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * (n : ℝ))) := by field_simp [hn0]
    rw [this, Real.sin_two_mul]
  have hcos_ne : Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [div_pos Real.pi_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega : 0 < n))),
        Real.pi_pos]
    · rw [div_lt_div_iff₀ (mul_pos two_pos (Nat.cast_pos.mpr (by omega : 0 < n))) two_pos]
      nlinarith [Real.pi_pos, show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rw [randicVertexEnergy_cycleGraph_eq_div hn v, sum_abs_cos_cycle_eq hn, harg,
    Real.sin_pi_div_two_sub, hdouble]
  field_simp [hn0, hcos_ne]

end CycleGraph

end Papers.arxiv_2509_22539

