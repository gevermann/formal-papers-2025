module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.Parameterized
public import Papers.arxiv_2512_20180.ApplicationsSteiner
public import Papers.arxiv_2512_20180.NederlofSteiner
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications of Theorem `t:fpt`: Section 6 Corollaries and Theorem `t:fpt-ptp` Parts (ii)–(iii)

Formalization of Section 6 (`main.tex:1091-1166`) of `arXiv:2512.20180`:

* **Corollary 1 (`main.tex:1098-1100`)**: Multiroot Quota Tree admits an `(α + 1)`-approximation
  (`4`-approximation for `α = 3`) in `O*(3^{|R|})` DP transitions and `≤ 2^{|R|}` single-root
  Quota Tree oracle calls (`corollary_mqt_fpt`, `corollary_mqt_fpt_four`).
* **Corollary 2 (`main.tex:1102-1106`)**: Multiroot Covering Steiner (and Multiroot Group Steiner)
  admits an `(α + 1)`-approximation in `O*(3^{|R|})` DP transitions and `≤ 2^{|R|}` single-root
  Covering Steiner oracle calls (`corollary_mcs_fpt`).
* **Corollary 3 (`main.tex:1119-1130`)**: Steiner Forest is proper (`steinerForest_isProper`) with
  `2 * p ≤ τ`, and is solved exactly for nonnegative integer weights `w` with budget `W` in
  `O*(2^{p + τ})` operations using Nederlof's inclusion-exclusion Steiner tree algorithm
  (`sfDP`, `corollary_steinerForest_fpt`, `sf_ops_bound`).
* **Theorem `t:fpt-ptp` Part (ii) (`main.tex:1141, 1148-1150`)**: G-P2P with `b(V) = 0` coincides
  with covering the proper family `{A : b(A) ≠ 0}` (`gp2p_isFeasible_iff_zeroFamily`) and is solved
  exactly in `O*(3^{τ₀})` time where `τ₀ = |{v : b(v) ≠ 0}| = numCores I.zeroFamily ∅`
  (`theorem_fpt_gp2p_zero`). We also formalize `gp2p_zero_reduces_steinerTree`, establishing that
  when `b(V) = 0` and `|{v : b(v) < 0}| = 1`, G-P2P encodes arbitrary Steiner Tree on `|K|`
  terminals (so the exact parameter of `I.zeroFamily` is `τ₀ = |{v : b(v) ≠ 0}|`, not
  `|{v : b(v) < 0}|`).
* **Theorem `t:fpt-ptp` Part (iii) (`main.tex:1143, 1152-1165`)**: G-P2P with charges in
  `{-1, 0, |V|}` coincides with connecting every red (`-1`) vertex to some blue (`|V|`) vertex
  (`gp2p_red_blue_feasible_iff`), and is solved exactly in `O*(3^τ)` time where
  `τ = |{v : b(v) < 0}|` (`rbDP`, `theorem_fpt_gp2p_red_blue`, `rbDP_ops_bound`).

Note: Theorem `t:fpt-ptp` Part (i) (`main.tex:1139, 1146`, `b(V) > 0`) relies directly on the
refuted non-symmetric half of Theorem `t:fpt` (`Section5Counterexamples.lean`) and is therefore
omitted here; see `Papers/arxiv_2512_20180/README.md`.

## Main definitions

* `sfBlockWeight`, `sfDP`, `sfTotalOps`: Nederlof-based `O*(2^{p + τ})` exact Steiner Forest DP.
* `rbBlockCost`, `rbDP`, `rbDPOps`: exact `O*(3^τ)` subset DP for `{-1, 0, |V|}`-charge G-P2P.

## Main results

* `corollary_mqt_fpt`, `corollary_mqt_fpt_four`: Corollary 1 (`main.tex:1098-1100`).
* `corollary_mcs_fpt`: Corollary 2 (`main.tex:1102-1106`).
* `steinerForest_isProper`, `steinerForest_two_mul_card_le`, `corollary_steinerForest_fpt`,
  `sf_ops_bound`: Corollary 3 (`main.tex:1119-1130`).
* `gp2p_isFeasible_iff_zeroFamily`, `theorem_fpt_gp2p_zero`, `gp2p_zero_reduces_steinerTree`:
  Theorem `t:fpt-ptp` Part (ii) (`main.tex:1141, 1148-1150`).
* `gp2p_red_blue_feasible_iff`, `theorem_fpt_gp2p_red_blue`, `rbDP_ops_bound`:
  Theorem `t:fpt-ptp` Part (iii) (`main.tex:1143, 1152-1165`).
-/

namespace Papers.arxiv_2512_20180

public section

section Corollary1And2

universe u
variable {V : Type u}

/-- **Corollary 1 (`main.tex:1098-1100`, general `α ≥ 1`)**: given any `α`-approximate Quota Tree
algorithm (`α ≥ 1`), the Section 5 subset DP `tsDP` solves Multiroot Quota Tree with approximation
ratio `α + 1` in `O*(3^{|R|})` DP transitions and `≤ 2^{|R|}` Quota Tree oracle calls. -/
theorem corollary_mqt_fpt [Fintype V] [DecidableEq V] {α : ℝ} (hα : 1 ≤ α)
    (qtAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg Q) ≤ α * edgeSetCost Q.cost R)
    (I : MultirootQuotaTreeInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    (∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤ (α + 1) * edgeSetCost I.cost J_opt) ∧
    tsDPOps (terminals I.family) ≤
      (Fintype.card V + 1) * 3 ^ I.roots.card + (Fintype.card V) ^ 2 * 2 ^ I.roots.card ∧
    tsHaloCalls (terminals I.family) ≤ 2 ^ I.roots.card := by
  classical
  have ⟨hdc, hemp, hsep⟩ := mqt_isDisjointnessCompliable I
  obtain ⟨haloAlg, hhalo⟩ := mqt_halo_oracle qtAlg hqt I hc
  obtain ⟨_, _, J_out, hOut_feas, _, hOut_le⟩ :=
    theorem_fpt_terminalSeparable hc hdc hemp hsep hα haloAlg hhalo hfeas
  have ⟨hops, hcalls⟩ := tsDP_ops_bound (terminals I.family)
  have hT_le : (terminals I.family).card ≤ I.roots.card :=
    Finset.card_le_card (mqt_terminals_subset_roots I)
  have h3 : 3 ^ (terminals I.family).card ≤ 3 ^ I.roots.card :=
    Nat.pow_le_pow_right (by norm_num) hT_le
  have h2 : 2 ^ (terminals I.family).card ≤ 2 ^ I.roots.card :=
    Nat.pow_le_pow_right (by norm_num) hT_le
  refine ⟨⟨J_out, hOut_feas, hOut_le⟩, ?_, hcalls.trans h2⟩
  calc tsDPOps (terminals I.family)
      ≤ (Fintype.card V + 1) * 3 ^ (terminals I.family).card +
          (Fintype.card V) ^ 2 * 2 ^ (terminals I.family).card := hops
    _ ≤ (Fintype.card V + 1) * 3 ^ I.roots.card + (Fintype.card V) ^ 2 * 2 ^ I.roots.card :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h2)

/-- **Corollary 1 (`main.tex:1098-1100`, `α = 3`)**: specializing `corollary_mqt_fpt` to Garg's
`3`-approximate Quota Tree algorithm (`[Garg3, JMP]`) yields a `4`-approximation for Multiroot
Quota Tree in `O*(3^{|R|})` time. -/
theorem corollary_mqt_fpt_four [Fintype V] [DecidableEq V]
    (qtAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg Q) ≤ 3 * edgeSetCost Q.cost R)
    (I : MultirootQuotaTreeInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    (∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤ 4 * edgeSetCost I.cost J_opt) ∧
    tsDPOps (terminals I.family) ≤
      (Fintype.card V + 1) * 3 ^ I.roots.card + (Fintype.card V) ^ 2 * 2 ^ I.roots.card ∧
    tsHaloCalls (terminals I.family) ≤ 2 ^ I.roots.card := by
  have h := corollary_mqt_fpt (α := 3) (by norm_num) qtAlg hqt I hc hfeas
  simpa [show (3 : ℝ) + 1 = 4 by norm_num] using h

/-- **Corollary 2 (`main.tex:1102-1106`)**: given any `α`-approximate single-root Covering Steiner
algorithm (`α ≥ 1`; in particular `α = O(log |𝒳| · log (max_{X ∈ 𝒳} |X|) · log n)` from
`[GKR, KRS]`), the Section 5 subset DP `tsDP` solves Multiroot Covering Steiner with approximation
ratio `α + 1` in `O*(3^{|R|})` DP transitions and `≤ 2^{|R|}` single-root Covering Steiner oracle
calls. -/
theorem corollary_mcs_fpt [Fintype V] [DecidableEq V] {α : ℝ} (hα : 1 ≤ α)
    (I : MultirootCoveringSteinerInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (csAlg : CoveringSteinerInstance V → Finset (Sym2 V))
    (hcs : ∀ (Q : CoveringSteinerInstance V),
      Q.graph ≤ I.graph →
      (∀ e, 0 ≤ Q.cost e) →
      Q.groups ⊆ I.roots.biUnion I.groups →
      (∀ X ∈ Q.groups, Q.demand X ≤ I.roots.sup (fun r => I.demand r X)) →
      (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (csAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (csAlg Q) ≤ α * edgeSetCost Q.cost R)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J) :
    (∃ J_out : Finset (Sym2 V),
      IsFeasibleCover I.graph I.family J_out ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover I.graph I.family J_opt →
        edgeSetCost I.cost J_out ≤ (α + 1) * edgeSetCost I.cost J_opt) ∧
    tsDPOps (terminals I.family) ≤
      (Fintype.card V + 1) * 3 ^ I.roots.card + (Fintype.card V) ^ 2 * 2 ^ I.roots.card ∧
    tsHaloCalls (terminals I.family) ≤ 2 ^ I.roots.card := by
  classical
  have ⟨hdc, hemp, hsep, hcores_le⟩ := mcs_props I
  let haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily I.family J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent) :=
    fun J c₀ _ => projectEdgeSet J (csAlg (I.residualHaloCS J c₀))
  have hhalo := mcs_halo_oracle hα I hc csAlg hcs
  obtain ⟨_, _, J_out, hOut_feas, _, hOut_le⟩ :=
    theorem_fpt_terminalSeparable hc hdc hemp hsep hα haloAlg hhalo hfeas
  have ⟨hops, hcalls⟩ := tsDP_ops_bound (terminals I.family)
  have hT_le : (terminals I.family).card ≤ I.roots.card := by
    rwa [← numCores_empty_eq_card_terminals hdc hemp]
  have h3 : 3 ^ (terminals I.family).card ≤ 3 ^ I.roots.card :=
    Nat.pow_le_pow_right (by norm_num) hT_le
  have h2 : 2 ^ (terminals I.family).card ≤ 2 ^ I.roots.card :=
    Nat.pow_le_pow_right (by norm_num) hT_le
  refine ⟨⟨J_out, hOut_feas, hOut_le⟩, ?_, hcalls.trans h2⟩
  calc tsDPOps (terminals I.family)
      ≤ (Fintype.card V + 1) * 3 ^ (terminals I.family).card +
          (Fintype.card V) ^ 2 * 2 ^ (terminals I.family).card := hops
    _ ≤ (Fintype.card V + 1) * 3 ^ I.roots.card + (Fintype.card V) ^ 2 * 2 ^ I.roots.card :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h2)

end Corollary1And2

section Corollary3SteinerForest

variable {V ι : Type*}

private theorem reachable_compEdges_local {V : Type*} [Fintype V] {J : Finset (Sym2 V)}
    {c₀ : (edgeGraph J).ConnectedComponent} {a b : V}
    (ha : a ∈ compVerts J c₀) (hb : b ∈ compVerts J c₀) :
    (edgeGraph (compEdges J c₀)).Reachable a b := by
  have hreach : (edgeGraph J).Reachable a b :=
    SimpleGraph.ConnectedComponent.exact
      ((mem_compVerts_iff.mp ha).trans (mem_compVerts_iff.mp hb).symm)
  obtain ⟨p⟩ := hreach
  have hlift : ∀ {x y : V} (q : (edgeGraph J).Walk x y),
      x ∈ compVerts J c₀ → (edgeGraph (compEdges J c₀)).Reachable x y := by
    intro x y q
    induction q with
    | nil => intro _; exact .refl _
    | @cons x₁ y₁ z₁ hxy _ ih =>
      intro hx₁
      have hy₁ : y₁ ∈ compVerts J c₀ :=
        mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans
            (mem_compVerts_iff.mp hx₁))
      have he_in : s(x₁, y₁) ∈ compEdges J c₀ :=
        mem_compEdges_iff.mpr ⟨(edgeGraph_adj_iff.mp hxy).1, fun w hw => by
          rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
      have hadj : (edgeGraph (compEdges J c₀)).Adj x₁ y₁ :=
        edgeGraph_adj_iff.mpr ⟨he_in, hxy.ne⟩
      exact hadj.reachable.trans (ih hy₁)
  exact hlift p ha

/-- The Steiner Forest set family `{A : ∃ i, A divides T_i}` (`main.tex:1116`) is proper and
does not contain `∅`. -/
theorem steinerForest_isProper [Fintype V] [DecidableEq V] (I : SteinerForestInstance V ι) :
    IsProper I.family ∧ (∅ : Finset V) ∉ I.family := by
  rw [isProper_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    obtain ⟨i, hdiv⟩ := (SteinerForestInstance.mem_family_iff I).mp hA
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hdiv
    obtain ⟨huT, huA⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hv
    by_cases hu' : u ∈ A'
    · left
      refine (SteinerForestInstance.mem_family_iff I).mpr ⟨i, divides_iff.mpr ⟨?_, ?_⟩⟩
      · exact ⟨u, Finset.mem_inter.mpr ⟨huT, hu'⟩⟩
      · exact ⟨v, Finset.mem_sdiff.mpr ⟨hvT, fun h => hvA (hsub h)⟩⟩
    · right
      refine (SteinerForestInstance.mem_family_iff I).mpr ⟨i, divides_iff.mpr ⟨?_, ?_⟩⟩
      · exact ⟨u, Finset.mem_inter.mpr ⟨huT, Finset.mem_sdiff.mpr ⟨huA, hu'⟩⟩⟩
      · exact ⟨v, Finset.mem_sdiff.mpr ⟨hvT, fun h => hvA (Finset.sdiff_subset h)⟩⟩
  · rw [isSymmetric_iff]
    intro A hA
    obtain ⟨i, hdiv⟩ := (SteinerForestInstance.mem_family_iff I).mp hA
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hdiv
    obtain ⟨huT, huA⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hv
    refine (SteinerForestInstance.mem_family_iff I).mpr ⟨i, divides_iff.mpr ⟨?_, ?_⟩⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨hvT, Finset.mem_compl.mpr hvA⟩⟩
    · exact ⟨u, Finset.mem_sdiff.mpr ⟨huT, fun h => (Finset.mem_compl.mp h) huA⟩⟩
  · intro h
    obtain ⟨i, hdiv⟩ := (SteinerForestInstance.mem_family_iff I).mp h
    obtain ⟨⟨u, hu⟩, _⟩ := divides_iff.mp hdiv
    simp at hu

/-- The terminals of a Steiner Forest instance are precisely `⋃_i T_i`. -/
theorem steinerForest_terminals_eq [Fintype V] [DecidableEq V] [Fintype ι]
    (I : SteinerForestInstance V ι) :
    terminals I.family = Finset.univ.biUnion I.group := by
  ext v
  rw [mem_terminals_iff, SteinerForestInstance.mem_family_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hdiv⟩
    obtain ⟨⟨u, hu⟩, _⟩ := divides_iff.mp hdiv
    obtain ⟨huT, huv⟩ := Finset.mem_inter.mp hu
    rw [Finset.mem_singleton] at huv
    exact ⟨i, Finset.mem_univ i, huv ▸ huT⟩
  · rintro ⟨i, _, hvT⟩
    have hcard := I.two_le_card i
    have hne : (I.group i \ {v}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : I.group i ⊆ {v} := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨w, hw⟩ := hne
    refine ⟨i, divides_iff.mpr ⟨⟨v, Finset.mem_inter.mpr ⟨hvT, Finset.mem_singleton_self v⟩⟩,
      ⟨w, hw⟩⟩⟩

/-- For Steiner Forest (`|T_i| ≥ 2` pairwise disjoint, `main.tex:1130`), `2 * p ≤ τ`. -/
theorem steinerForest_two_mul_card_le [Fintype V] [DecidableEq V] [Fintype ι]
    (I : SteinerForestInstance V ι) :
    2 * Fintype.card ι ≤ (terminals I.family).card := by
  rw [steinerForest_terminals_eq, Finset.card_biUnion]
  · calc 2 * Fintype.card ι = ∑ _i ∈ (Finset.univ : Finset ι), 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ (Finset.univ : Finset ι), (I.group i).card :=
          Finset.sum_le_sum fun i _ => I.two_le_card i
  · intro i _ j _ hij
    exact I.pairwise_disjoint hij

/-- Feasibility equivalence for Steiner Forest (`main.tex:1115-1116`): `J` is a feasible
`I.family`-cover iff `J ⊆ E(G)` and every terminal group `T_i` lies inside a single connected
component of `(V, J)`. -/
theorem steinerForest_feasible_iff [Finite V] [DecidableEq V]
    (I : SteinerForestInstance V ι) {J : Finset (Sym2 V)} :
    IsFeasibleCover I.graph I.family J ↔
      (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
      ∀ i : ι, ∀ u ∈ I.group i, ∀ v ∈ I.group i, (edgeGraph J).Reachable u v := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isFeasibleCover_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hcov i u hu v hv
    by_contra hnr
    let C := compVerts J ((edgeGraph J).connectedComponentMk u)
    have huC : u ∈ C := mem_compVerts_iff.mpr rfl
    have hvC : v ∉ C := fun h =>
      hnr (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp h)).symm
    have hCF : C ∈ I.family :=
      (SteinerForestInstance.mem_family_iff I).mpr
        ⟨i, divides_iff.mpr ⟨⟨u, Finset.mem_inter.mpr ⟨hu, huC⟩⟩,
          ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvC⟩⟩⟩⟩
    obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) C hCF)
    obtain ⟨a, b, rfl, haC, hbC⟩ := edgeCoversSet_iff.mp hecov
    have hadj : (edgeGraph J).Adj a b := edgeGraph_adj_iff.mpr ⟨heJ, fun h => hbC (h ▸ haC)⟩
    have hEq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    exact hbC (mem_compVerts_iff.mpr (hEq.symm.trans (mem_compVerts_iff.mp haC)))
  · intro hconn
    rw [coversFamily_iff]
    intro A hA
    obtain ⟨i, hdiv⟩ := (SteinerForestInstance.mem_family_iff I).mp hA
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := divides_iff.mp hdiv
    obtain ⟨huT, huA⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hv
    by_contra hnotcov
    exact hvA ((mem_iff_of_reachable_of_not_covers hnotcov (hconn i u huT v hvT)).mp huA)

/-- Minimum integer weight `≤ W` of a Steiner tree spanning `⋃_{i ∈ S} T_i` in `I.graph`,
computed directly from Nederlof's `O*(2^|K|)` inclusion-exclusion counts `nederlofIE`. -/
noncomputable def sfBlockWeight [Fintype V] [DecidableEq V]
    (I : SteinerForestInstance V ι) (w : Sym2 V → ℕ) (W : ℕ) (S : Finset ι) : Option ℕ := by
  classical
  exact if hK : ∃ r, r ∈ S.biUnion I.group then
    let valid := (Finset.range (W + 1)).filter fun c =>
      ∃ m ∈ Finset.range (Fintype.card V),
        0 < nederlofIE I.graph w (S.biUnion I.group) hK.choose m c
    if hne : valid.Nonempty then some (valid.min' hne) else none
  else none

/-- Soundness and completeness of `sfBlockWeight` via `nederlofIE_pos_iff`. -/
theorem sfBlockWeight_spec [Fintype V] [DecidableEq V]
    (I : SteinerForestInstance V ι) (w : Sym2 V → ℕ) (W : ℕ)
    {S : Finset ι} (hSne : S.Nonempty) :
    (∀ d, sfBlockWeight I w W S = some d →
      d ≤ W ∧ ∃ H : Finset (Sym2 V),
        IsSteinerSpanning I.graph (S.biUnion I.group) H ∧ ∑ e ∈ H, w e ≤ d) ∧
    (∀ H : Finset (Sym2 V),
      IsSteinerSpanning I.graph (S.biUnion I.group) H → ∑ e ∈ H, w e ≤ W →
        ∃ d, sfBlockWeight I w W S = some d ∧ d ≤ ∑ e ∈ H, w e) := by
  classical
  have hK : ∃ r, r ∈ S.biUnion I.group := by
    obtain ⟨i, hiS⟩ := hSne
    have hpos : 0 < (I.group i).card := by have := I.two_le_card i; omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    exact ⟨r, Finset.mem_biUnion.mpr ⟨i, hiS, hr⟩⟩
  let valid := (Finset.range (W + 1)).filter fun c =>
    ∃ m ∈ Finset.range (Fintype.card V),
      0 < nederlofIE I.graph w (S.biUnion I.group) hK.choose m c
  have hsf_eq : sfBlockWeight I w W S =
      if hne : valid.Nonempty then some (valid.min' hne) else none := by
    unfold sfBlockWeight
    simp only [hK, ↓reduceDIte, valid]
  constructor
  · intro d hd
    rw [hsf_eq] at hd
    by_cases hne : valid.Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at hd
      subst hd
      have hmem := Finset.min'_mem valid hne
      obtain ⟨hc_rng, m, hm_rng, hpos⟩ := Finset.mem_filter.mp hmem
      have hdW : valid.min' hne ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_rng)
      have hmV : m < Fintype.card V := Finset.mem_range.mp hm_rng
      obtain ⟨H, hHsp, hHwt⟩ :=
        (nederlofIE_pos_iff hK.choose_spec (valid.min' hne)).mp
          ⟨m, hmV, valid.min' hne, le_rfl, hpos⟩
      exact ⟨hdW, H, hHsp, hHwt⟩
    · simp only [hne, ↓reduceDIte, reduceCtorEq] at hd
  · intro H hHsp hHwt
    obtain ⟨m, hmV, c, hcH, hpos⟩ :=
      (nederlofIE_pos_iff hK.choose_spec (∑ e ∈ H, w e)).mpr ⟨H, hHsp, le_rfl⟩
    have hc_in : c ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcH.trans hHwt)),
       m, Finset.mem_range.mpr hmV, hpos⟩
    have hne : valid.Nonempty := ⟨c, hc_in⟩
    refine ⟨valid.min' hne, ?_, (Finset.min'_le valid c hc_in).trans hcH⟩
    rw [hsf_eq]; simp only [hne, ↓reduceDIte]

/-- **Steiner Forest group-subset DP (`main.tex:1122-1127`)**: `2^p` entries indexed by subsets
`U ⊆ {1, ..., p}`, using Nederlof's `O*(2^|K|)` table `sfBlockWeight` for each nonempty
block `S ⊆ U`. -/
noncomputable def sfDP [Fintype V] [DecidableEq V] [DecidableEq ι]
    (I : SteinerForestInstance V ι) (w : Sym2 V → ℕ) (W : ℕ) (U : Finset ι) : Option ℝ :=
  if U = ∅ then some 0
  else
    optMinFinset (U.powerset.erase ∅).attach (fun S =>
      have hlt : (U \ S.1).card < U.card := by
        have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2
        have hne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1
        rw [Finset.card_sdiff_of_subset hsub]
        have hpos := hne.card_pos; have hle := Finset.card_le_card hsub; omega
      optAdd ((sfBlockWeight I w W S.1).map (Nat.cast : ℕ → ℝ)) (sfDP I w W (U \ S.1)))
termination_by U.card

theorem sfDP_sound [Fintype V] [DecidableEq V] [DecidableEq ι]
    (I : SteinerForestInstance V ι) (w : Sym2 V → ℕ) (W : ℕ) :
    ∀ {n : ℕ} {U : Finset ι} {d : ℝ}, U.card = n →
      sfDP I w W U = some d →
      ∃ J : Finset (Sym2 V),
        (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
        (∀ i ∈ U, ∀ u ∈ I.group i, ∀ v ∈ I.group i, (edgeGraph J).Reachable u v) ∧
        ((∑ e ∈ J, w e : ℕ) : ℝ) ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U d hcard hd
    classical
    rw [sfDP] at hd
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, Option.some.injEq] at hd
      refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ hi => (Finset.notMem_empty _ hi).elim, by simp [hd]⟩
    · simp only [hU0, ↓reduceIte] at hd
      obtain ⟨S, _, hSeq⟩ := exists_mem_of_optMinFinset_eq_some hd
      have hSU : S.1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2
      have hSne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1
      cases h1 : sfBlockWeight I w W S.1 with
      | none => rw [h1, Option.map_none, optAdd_none_left] at hSeq; cases hSeq
      | some d₁ =>
        cases h2 : sfDP I w W (U \ S.1) with
        | none => rw [h1, h2, Option.map_some, optAdd_none_right] at hSeq; cases hSeq
        | some d₂ =>
          rw [h1, h2, Option.map_some, optAdd_some_some, Option.some.injEq] at hSeq
          obtain ⟨_, H₁, hH₁_sp, hH₁_wt⟩ := (sfBlockWeight_spec I w W hSne).1 d₁ h1
          have hH₁_sp' := isSteinerSpanning_iff.mp hH₁_sp
          have hlt : (U \ S.1).card < n := by
            rw [Finset.card_sdiff_of_subset hSU]
            have := hSne.card_pos; have := Finset.card_le_card hSU; omega
          obtain ⟨H₂, hH₂_G, hH₂_conn, hH₂_wt⟩ := ih (U \ S.1).card hlt rfl h2
          refine ⟨H₁ ∪ H₂, fun e he => (Finset.mem_union.mp he).elim (hH₁_sp'.1 e) (hH₂_G e),
            fun i hiU u hu v hv => ?_, ?_⟩
          · have hsub_reach : ∀ {A : Finset (Sym2 V)}, A ⊆ H₁ ∪ H₂ →
                (edgeGraph A).Reachable u v → (edgeGraph (H₁ ∪ H₂)).Reachable u v := by
              intro A hA ⟨p⟩
              exact ⟨p.map (SimpleGraph.Hom.ofLE (fun a b hab =>
                edgeGraph_adj_iff.mpr ⟨hA (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
            by_cases hiS : i ∈ S.1
            · exact hsub_reach Finset.subset_union_left
                (hH₁_sp'.2 u (Finset.mem_biUnion.mpr ⟨i, hiS, hu⟩)
                  v (Finset.mem_biUnion.mpr ⟨i, hiS, hv⟩))
            · exact hsub_reach Finset.subset_union_right
                (hH₂_conn i (Finset.mem_sdiff.mpr ⟨hiU, hiS⟩) u hu v hv)
          · have hsum_le : ∑ e ∈ H₁ ∪ H₂, w e ≤ ∑ e ∈ H₁, w e + ∑ e ∈ H₂, w e := by
              have h := Finset.sum_union_inter (s₁ := H₁) (s₂ := H₂) (f := w)
              omega
            have h1R : ((∑ e ∈ H₁, w e : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hH₁_wt
            have hsumR : ((∑ e ∈ H₁ ∪ H₂, w e : ℕ) : ℝ) ≤
                ((∑ e ∈ H₁, w e : ℕ) : ℝ) + ((∑ e ∈ H₂, w e : ℕ) : ℝ) := by
              exact_mod_cast hsum_le
            linarith

theorem sfDP_complete [Fintype V] [DecidableEq V] [DecidableEq ι]
    (I : SteinerForestInstance V ι) (w : Sym2 V → ℕ) (W : ℕ) :
    ∀ {n : ℕ} {U : Finset ι} {J : Finset (Sym2 V)}, U.card = n →
      (∀ e ∈ J, e ∈ I.graph.edgeSet) →
      (∀ i ∈ U, ∀ u ∈ I.group i, ∀ v ∈ I.group i, (edgeGraph J).Reachable u v) →
      ∑ e ∈ J, w e ≤ W →
      optLE (sfDP I w W U) (some ((∑ e ∈ J, w e : ℕ) : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U J hcard hJG hJconn hJW
    classical
    rw [sfDP]
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, optLE_some_some]
      exact Nat.cast_nonneg _
    · simp only [hU0, ↓reduceIte]
      obtain ⟨i₀, hi₀U⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
      have hi₀_pos : 0 < (I.group i₀).card := by have := I.two_le_card i₀; omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hi₀_pos
      let c₀ := (edgeGraph J).connectedComponentMk u₀
      let S : Finset ι := U.filter (fun i => I.group i ⊆ compVerts J c₀)
      let H : Finset (Sym2 V) := compEdges J c₀
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨hi₀U, fun v hv =>
        mem_compVerts_iff.mpr
          (SimpleGraph.ConnectedComponent.eq.mpr (hJconn i₀ hi₀U u₀ hu₀ v hv)).symm⟩
      have hSne : S.Nonempty := ⟨i₀, hi₀S⟩
      have hSU : S ⊆ U := Finset.filter_subset _ U
      have hHsub : H ⊆ J := fun e he => (mem_compEdges_iff.mp he).1
      have hH_sp : IsSteinerSpanning I.graph (S.biUnion I.group) H := by
        refine isSteinerSpanning_iff.mpr ⟨fun e he => hJG e (hHsub he), fun a ha b hb => ?_⟩
        obtain ⟨ia, hiaS, haT⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨ib, hibS, hbT⟩ := Finset.mem_biUnion.mp hb
        exact reachable_compEdges_local
          ((Finset.mem_filter.mp hiaS).2 haT) ((Finset.mem_filter.mp hibS).2 hbT)
      have hH_wt : ∑ e ∈ H, w e ≤ W := (Finset.sum_le_sum_of_subset hHsub).trans hJW
      obtain ⟨d₁, hd₁_eq, hd₁_le⟩ := (sfBlockWeight_spec I w W hSne).2 H hH_sp hH_wt
      have hJdiff_conn : ∀ i ∈ U \ S, ∀ a ∈ I.group i, ∀ b ∈ I.group i,
          (edgeGraph (J \ H)).Reachable a b := by
        intro i hi a ha b hb
        have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
        have hiNotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hnotSub : ¬ I.group i ⊆ compVerts J c₀ := fun h =>
          hiNotS (Finset.mem_filter.mpr ⟨hiU, h⟩)
        obtain ⟨x, hxT, hxNotC⟩ := Finset.not_subset.mp hnotSub
        have haNotC : a ∉ compVerts J c₀ := fun haC =>
          hxNotC (mem_compVerts_iff.mpr
            ((SimpleGraph.ConnectedComponent.eq.mpr (hJconn i hiU a ha x hxT)).symm.trans
              (mem_compVerts_iff.mp haC)))
        obtain ⟨p⟩ := hJconn i hiU a ha b hb
        have hlift : ∀ {y z : V} (q : (edgeGraph J).Walk y z),
            y ∉ compVerts J c₀ → (edgeGraph (J \ H)).Reachable y z := by
          intro y z q
          induction q with
          | nil => intro _; exact .refl _
          | @cons y₁ y₂ z₁ hy₁y₂ _ ihq =>
            intro hy₁NotC
            have hy₂NotC : y₂ ∉ compVerts J c₀ := fun hy₂C =>
              hy₁NotC (mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hy₁y₂.reachable).trans
                  (mem_compVerts_iff.mp hy₂C)))
            have heNotH : s(y₁, y₂) ∉ H := fun heH =>
              hy₁NotC ((mem_compEdges_iff.mp heH).2 y₁ (Sym2.mem_mk_left y₁ y₂))
            have hadj' : (edgeGraph (J \ H)).Adj y₁ y₂ :=
              edgeGraph_adj_iff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨(edgeGraph_adj_iff.mp hy₁y₂).1, heNotH⟩, hy₁y₂.ne⟩
            exact hadj'.reachable.trans (ihq hy₂NotC)
        exact hlift p haNotC
      have hlt : (U \ S).card < n := by
        rw [Finset.card_sdiff_of_subset hSU]
        have := hSne.card_pos; have := Finset.card_le_card hSU; omega
      have hrest := ih (U \ S).card hlt rfl (fun e he => hJG e (Finset.sdiff_subset he))
        hJdiff_conn ((Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans hJW)
      have hSmem : S ∈ U.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hSne, Finset.mem_powerset.mpr hSU⟩
      have hmin := optMinFinset_le (a := ⟨S, hSmem⟩) (f := fun S' =>
        optAdd ((sfBlockWeight I w W S'.1).map (Nat.cast : ℕ → ℝ)) (sfDP I w W (U \ S'.1)))
        (Finset.mem_attach _ _)
      have h1_le : optLE ((sfBlockWeight I w W S).map (Nat.cast : ℕ → ℝ))
          (some ((∑ e ∈ H, w e : ℕ) : ℝ)) := by
        rw [hd₁_eq, Option.map_some, optLE_some_some]; exact Nat.cast_le.mpr hd₁_le
      have hcomb := optLE_trans hmin (optAdd_mono h1_le hrest)
      have hsplit : ∑ e ∈ H, w e + ∑ e ∈ J \ H, w e = ∑ e ∈ J, w e := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHsub]
      rw [optAdd_some_some] at hcomb
      have hcast : ((∑ e ∈ H, w e : ℕ) : ℝ) + ((∑ e ∈ J \ H, w e : ℕ) : ℝ) =
          ((∑ e ∈ J, w e : ℕ) : ℝ) := by exact_mod_cast hsplit
      rwa [hcast] at hcomb

/-- **Corollary 3 (`main.tex:1119-1127`)**: for any Steiner Forest instance with integer edge
weights `w : Sym2 V → ℕ` and budget `W : ℕ` (such that some feasible solution has weight `≤ W`),
the Nederlof-backed group-subset DP `sfDP` finds an exact minimum-weight feasible Steiner Forest
solution. -/
theorem corollary_steinerForest_fpt [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (I : SteinerForestInstance V ι) (w : Sym2 V → ℕ) (W : ℕ)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover I.graph I.family J ∧ ∑ e ∈ J, w e ≤ W) :
    ∃ d : ℝ, sfDP I w W Finset.univ = some d ∧
      ∃ J_opt : Finset (Sym2 V),
        IsFeasibleCover I.graph I.family J_opt ∧
        ((∑ e ∈ J_opt, w e : ℕ) : ℝ) = d ∧
        ∀ J' : Finset (Sym2 V), IsFeasibleCover I.graph I.family J' →
          ∑ e ∈ J_opt, w e ≤ ∑ e ∈ J', w e := by
  obtain ⟨J₀, hJ₀, hJ₀W⟩ := hfeas
  obtain ⟨hJ₀G, hJ₀conn⟩ := (steinerForest_feasible_iff I).mp hJ₀
  have hle0 := sfDP_complete I w W (U := Finset.univ) rfl hJ₀G (fun i _ => hJ₀conn i) hJ₀W
  cases hd : sfDP I w W Finset.univ with
  | none => rw [hd] at hle0; exact (optLE_none_some.mp hle0).elim
  | some d =>
    rw [hd, optLE_some_some] at hle0
    obtain ⟨J_opt, hOptG, hOptConn, hOptLe⟩ := sfDP_sound I w W rfl hd
    have hOptFeas : IsFeasibleCover I.graph I.family J_opt :=
      (steinerForest_feasible_iff I).mpr ⟨hOptG, fun i => hOptConn i (Finset.mem_univ i)⟩
    have hOptW : ∑ e ∈ J_opt, w e ≤ W := by
      have h1 : ((∑ e ∈ J_opt, w e : ℕ) : ℝ) ≤ (W : ℝ) :=
        hOptLe.trans (hle0.trans (Nat.cast_le.mpr hJ₀W))
      exact Nat.cast_le.mp h1
    have hge_d : d ≤ ((∑ e ∈ J_opt, w e : ℕ) : ℝ) := by
      have h := sfDP_complete I w W (U := Finset.univ) rfl hOptG
        (fun i _ => hOptConn i (Finset.mem_univ i)) hOptW
      rw [hd, optLE_some_some] at h; exact h
    refine ⟨d, rfl, J_opt, hOptFeas, le_antisymm hOptLe hge_d, fun J' hJ' => ?_⟩
    by_cases hJ'W : ∑ e ∈ J', w e ≤ W
    · obtain ⟨hJ'G, hJ'conn⟩ := (steinerForest_feasible_iff I).mp hJ'
      have h := sfDP_complete I w W (U := Finset.univ) rfl hJ'G (fun i _ => hJ'conn i) hJ'W
      rw [hd, optLE_some_some] at h
      exact Nat.cast_le.mp (hOptLe.trans h)
    · omega

/-- Total DP operation count of the `O*(2^{p + τ})` Steiner Forest algorithm: summing Nederlof's
`nederlofTotalOps` over all nonempty `S ⊆ Finset.univ` (`2^p - 1` subsets) plus the `3^p`
group-subset DP transitions. -/
noncomputable def sfTotalOps [Fintype V] [DecidableEq V] [Fintype ι]
    (I : SteinerForestInstance V ι) (W : ℕ) : ℕ := by
  classical
  exact (∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
    if hK : ∃ r, r ∈ S.biUnion I.group then
      nederlofTotalOps (S.biUnion I.group) hK.choose W
    else 0) +
  ∑ U ∈ (Finset.univ : Finset ι).powerset, (U.powerset.erase ∅).card

/-- **Running-time bound for Corollary 3 (`main.tex:1120-1130`)**:
`sfTotalOps I W ≤ 2^{p + τ} * (|V|^4 * (W + 1)^2 + 1)`, and `2^{2 * (p + τ)} ≤ 3^{2 * τ}`
(equivalently `2^{p + τ} ≤ 3^τ`) since `2 * p ≤ τ`. -/
theorem sf_ops_bound [Fintype V] [DecidableEq V] [Fintype ι]
    (I : SteinerForestInstance V ι) (W : ℕ) :
    sfTotalOps I W ≤
      2 ^ (Fintype.card ι + (terminals I.family).card) *
        ((Fintype.card V) ^ 4 * (W + 1) ^ 2 + 1) ∧
    2 ^ (2 * (Fintype.card ι + (terminals I.family).card)) ≤
      3 ^ (2 * (terminals I.family).card) := by
  classical
  have h2p : 2 * Fintype.card ι ≤ (terminals I.family).card := steinerForest_two_mul_card_le I
  refine ⟨?_, two_pow_add_le_three_pow h2p⟩
  unfold sfTotalOps
  have h1 : (∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      if hK : ∃ r, r ∈ S.biUnion I.group then
        nederlofTotalOps (S.biUnion I.group) hK.choose W
      else 0) ≤
      2 ^ (Fintype.card ι + (terminals I.family).card) *
        ((Fintype.card V) ^ 4 * (W + 1) ^ 2) := by
    have hterm : ∀ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
        (if hK : ∃ r, r ∈ S.biUnion I.group then
          nederlofTotalOps (S.biUnion I.group) hK.choose W
        else 0) ≤
        2 ^ (terminals I.family).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2) := by
      intro S _
      split_ifs with hK
      · have hsub : S.biUnion I.group ⊆ terminals I.family := by
          rw [steinerForest_terminals_eq]
          intro v hv
          obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
        have hpow : 2 ^ (S.biUnion I.group).card ≤ 2 ^ (terminals I.family).card :=
          Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hsub)
        calc nederlofTotalOps (S.biUnion I.group) hK.choose W
            ≤ 2 ^ (S.biUnion I.group).card * (Fintype.card V) ^ 4 * (W + 1) ^ 2 :=
              nederlof_ops_bound _ _ _
          _ = 2 ^ (S.biUnion I.group).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2) := by ring
          _ ≤ 2 ^ (terminals I.family).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2) :=
              Nat.mul_le_mul_right _ hpow
      · exact Nat.zero_le _
    calc (∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅, _)
        ≤ ∑ _S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
            2 ^ (terminals I.family).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ : Finset ι).powerset.erase ∅).card *
            (2 ^ (terminals I.family).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ Fintype.card ι *
            (2 ^ (terminals I.family).card * ((Fintype.card V) ^ 4 * (W + 1) ^ 2)) := by
          refine Nat.mul_le_mul_right _ ?_
          calc ((Finset.univ : Finset ι).powerset.erase ∅).card
              ≤ (Finset.univ : Finset ι).powerset.card :=
                Finset.card_le_card (Finset.erase_subset _ _)
            _ = 2 ^ Fintype.card ι := by rw [Finset.card_powerset, Finset.card_univ]
      _ = 2 ^ (Fintype.card ι + (terminals I.family).card) *
            ((Fintype.card V) ^ 4 * (W + 1) ^ 2) := by rw [pow_add, mul_assoc]
  have h2 : ∑ U ∈ (Finset.univ : Finset ι).powerset, (U.powerset.erase ∅).card ≤
      2 ^ (Fintype.card ι + (terminals I.family).card) := by
    calc ∑ U ∈ (Finset.univ : Finset ι).powerset, (U.powerset.erase ∅).card
        ≤ ∑ U ∈ (Finset.univ : Finset ι).powerset, U.powerset.card :=
          Finset.sum_le_sum fun U _ => Finset.card_le_card (Finset.erase_subset _ _)
      _ = ∑ U ∈ (Finset.univ : Finset ι).powerset, 2 ^ U.card :=
          Finset.sum_congr rfl fun U _ => Finset.card_powerset U
      _ = 3 ^ Fintype.card ι := by rw [sum_powerset_two_pow, Finset.card_univ]
      _ ≤ 4 ^ Fintype.card ι := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * Fintype.card ι) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (Fintype.card ι + (terminals I.family).card) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 2 ^ (Fintype.card ι + (terminals I.family).card) *
      ((Fintype.card V) ^ 4 * (W + 1) ^ 2 + 1) =
      2 ^ (Fintype.card ι + (terminals I.family).card) * ((Fintype.card V) ^ 4 * (W + 1) ^ 2) +
        2 ^ (Fintype.card ι + (terminals I.family).card) := by ring
  omega

end Corollary3SteinerForest

section TheoremFptPtPPart2

variable {V : Type*}

/-- When `b(V) = 0`, the terminals of `I.zeroFamily = {A : b(A) ≠ 0}` are all nonzero-charge
vertices. -/
theorem gp2p_zero_terminals [Fintype V] (I : GP2PInstance V) :
    terminals I.zeroFamily = Finset.univ.filter (fun v => I.charge v ≠ 0) := by
  ext v
  rw [mem_terminals_iff, GP2PInstance.mem_zeroFamily_iff, Finset.mem_filter]
  simp

/-- **Zero-sum G-P2P equivalence (`main.tex:1148-1150`)**: whenever `I.totalCharge = 0`,
a subgraph `J` is feasible for G-P2P iff `J` is a feasible cover of the proper family
`I.zeroFamily = {A : b(A) ≠ 0}`. -/
theorem gp2p_isFeasible_iff_zeroFamily [Fintype V]
    (I : GP2PInstance V) (htot : I.totalCharge = 0) {J : Finset (Sym2 V)} :
    I.IsFeasible J ↔ IsFeasibleCover I.graph I.zeroFamily J := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  rw [GP2PInstance.isFeasible_iff, isFeasibleCover_iff]
  refine and_congr_right fun _ => ?_
  have hsum_comps :
      ∑ c : (edgeGraph J).ConnectedComponent, ∑ v ∈ compVerts J c, I.charge v = 0 := by
    have hpart : (Finset.univ : Finset (edgeGraph J).ConnectedComponent).biUnion (compVerts J) =
        Finset.univ := by
      ext v; simp [mem_compVerts_iff]
    rw [← Finset.sum_biUnion, hpart, ← GP2PInstance.totalCharge_eq, htot]
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((mem_compVerts_iff.mp hv₁).symm.trans (mem_compVerts_iff.mp hv₂))
  constructor
  · intro hcomp
    have hzero : ∀ c : (edgeGraph J).ConnectedComponent, ∑ v ∈ compVerts J c, I.charge v = 0 := by
      intro c
      have hge := hcomp c
      have hrest : 0 ≤ ∑ c' ∈ Finset.univ.erase c, ∑ v ∈ compVerts J c', I.charge v :=
        Finset.sum_nonneg fun c' _ => hcomp c'
      have hadd := Finset.add_sum_erase Finset.univ (fun c' => ∑ v ∈ compVerts J c', I.charge v)
        (Finset.mem_univ c)
      linarith
    rw [coversFamily_iff]
    intro A hA
    rw [GP2PInstance.mem_zeroFamily_iff] at hA
    by_contra hnotcov
    obtain ⟨B, hB⟩ := exists_uncontract_eq_of_not_covers hnotcov
    have hsumA : ∑ v ∈ A, I.charge v = ∑ c ∈ B, ∑ v ∈ compVerts J c, I.charge v := by
      rw [← hB]
      have hEq : uncontract J B = B.biUnion (compVerts J) := by
        ext v; simp only [mem_uncontract_iff, Finset.mem_biUnion, mem_compVerts_iff]
        exact ⟨fun hv => ⟨_, hv, rfl⟩, fun ⟨_, hc, h⟩ => h ▸ hc⟩
      rw [hEq, Finset.sum_biUnion]
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((mem_compVerts_iff.mp hv₁).symm.trans (mem_compVerts_iff.mp hv₂))
    rw [hsumA] at hA
    exact hA (Finset.sum_eq_zero fun c _ => hzero c)
  · intro hcov c
    by_contra hlt
    push Not at hlt
    have hmem : compVerts J c ∈ I.zeroFamily :=
      (GP2PInstance.mem_zeroFamily_iff I).mpr (ne_of_lt hlt)
    obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) _ hmem)
    obtain ⟨a, b, rfl, ha, hb⟩ := edgeCoversSet_iff.mp hecov
    have hadj : (edgeGraph J).Adj a b := edgeGraph_adj_iff.mpr ⟨heJ, fun h => hb (h ▸ ha)⟩
    have hEq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    exact hb (mem_compVerts_iff.mpr (hEq.symm.trans (mem_compVerts_iff.mp ha)))

/-- **Theorem `t:fpt-ptp` Part (ii) (`main.tex:1141, 1148-1150`)**: for any G-P2P instance `I` with
`I.totalCharge = 0` and nonnegative edge costs, `properDP I.graph I.cost I.zeroFamily` solves `I`
exactly in `O*(3^{τ₀})` DP transitions, where `τ₀ = |{v : b(v) ≠ 0}| = numCores I.zeroFamily ∅`. -/
theorem theorem_fpt_gp2p_zero [Fintype V] [DecidableEq V]
    (I : GP2PInstance V) (hc : ∀ e, 0 ≤ I.cost e) (htot : I.totalCharge = 0)
    (hfeas : ∃ J : Finset (Sym2 V), I.IsFeasible J) :
    (∃ d : ℝ, properDP I.graph I.cost I.zeroFamily (terminals I.zeroFamily) = some d ∧
      ∃ J_opt : Finset (Sym2 V),
        I.IsFeasible J_opt ∧
        edgeSetCost I.cost J_opt = d ∧
        ∀ J' : Finset (Sym2 V), I.IsFeasible J' →
          edgeSetCost I.cost J_opt ≤ edgeSetCost I.cost J') ∧
    properDPOps (terminals I.zeroFamily) ≤
      (Fintype.card V + 1) * 3 ^ (Finset.univ.filter (fun v => I.charge v ≠ 0)).card +
        (Fintype.card V) ^ 2 * 2 ^ (Finset.univ.filter (fun v => I.charge v ≠ 0)).card := by
  have ⟨hprop, hemp⟩ := gp2p_zeroFamily_isProper I htot
  have hfeas' : ∃ J, IsFeasibleCover I.graph I.zeroFamily J := by
    obtain ⟨J, hJ⟩ := hfeas; exact ⟨J, (gp2p_isFeasible_iff_zeroFamily I htot).mp hJ⟩
  obtain ⟨d, hd, J_opt, hOpt, hOptCost⟩ := theorem_fpt_proper hc hprop hemp hfeas'
  have hOpt' := isOptimalCover_iff.mp hOpt
  refine ⟨⟨d, hd, J_opt, (gp2p_isFeasible_iff_zeroFamily I htot).mpr hOpt'.1, hOptCost,
    fun J' hJ' => hOpt'.2 J' ((gp2p_isFeasible_iff_zeroFamily I htot).mp hJ')⟩, ?_⟩
  have hops := properDP_ops_bound (terminals I.zeroFamily)
  have hcard : (terminals I.zeroFamily).card =
      (Finset.univ.filter (fun v => I.charge v ≠ 0)).card := by rw [gp2p_zero_terminals]
  rwa [hcard] at hops

/-- **Parameter distinction for Theorem `t:fpt-ptp` Part (ii) (`main.tex:390, 1148-1150`)**:
for any graph `G` and terminal set `K` (`|K| ≥ 2`) with root `r ∈ K`, the zero-sum G-P2P instance
with `b(r) = -(|K| - 1)`, `b(v) = +1` for `v ∈ K \ {r}`, and `b(v) = 0` elsewhere has
`I.totalCharge = 0`, exactly **1** negative vertex (`|{v : b(v) < 0}| = 1`), `|K|` nonzero cores
(`numCores I.zeroFamily ∅ = |K|`), and feasibility coinciding 1:1 with `IsSteinerSpanning G K J`.
Consequently `numCores I.zeroFamily ∅` is unbounded as a function of `|{v : b(v) < 0}|`, and the
`O*(3^τ)` bound in Part (ii) requires `τ = |{v : b(v) ≠ 0}| = numCores I.zeroFamily ∅` rather than
`|{v : b(v) < 0}|`. -/
theorem gp2p_zero_reduces_steinerTree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) {K : Finset V} {r : V} (hr : r ∈ K) (hK2 : 2 ≤ K.card) :
    let I : GP2PInstance V :=
      { graph := G
        cost := c
        charge := fun v => if v = r then -((K.card - 1 : ℕ) : ℤ) else if v ∈ K then 1 else 0 }
    I.totalCharge = 0 ∧
    (Finset.univ.filter (fun v => I.charge v < 0)).card = 1 ∧
    numCores I.zeroFamily ∅ = K.card ∧
    ∀ J : Finset (Sym2 V), I.IsFeasible J ↔ IsSteinerSpanning G K J := by
  classical
  let I : GP2PInstance V :=
    { graph := G
      cost := c
      charge := fun v => if v = r then -((K.card - 1 : ℕ) : ℤ) else if v ∈ K then 1 else 0 }
  change I.totalCharge = 0 ∧
    (Finset.univ.filter (fun v => I.charge v < 0)).card = 1 ∧
    numCores I.zeroFamily ∅ = K.card ∧
    ∀ J : Finset (Sym2 V), I.IsFeasible J ↔ IsSteinerSpanning G K J
  have hK1 : 1 ≤ K.card - 1 := by omega
  have hsumK : ∑ v ∈ K, I.charge v = 0 := by
    rw [← Finset.add_sum_erase K I.charge hr]
    have h1 : I.charge r = -((K.card - 1 : ℕ) : ℤ) := by simp [I]
    have h2 : ∑ v ∈ K.erase r, I.charge v = ((K.card - 1 : ℕ) : ℤ) := by
      have heq : ∑ v ∈ K.erase r, I.charge v = ∑ _v ∈ K.erase r, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : v ≠ r := (Finset.mem_erase.mp hv).1
        have hvK : v ∈ K := (Finset.mem_erase.mp hv).2
        simp [I, hne, hvK]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem hr, nsmul_eq_mul, mul_one]
    linarith
  have htot : I.totalCharge = 0 := by
    rw [GP2PInstance.totalCharge_eq, ← Finset.sum_subset (Finset.subset_univ K)]
    · exact hsumK
    · intro v _ hvK
      have hvr : v ≠ r := fun h => hvK (h ▸ hr)
      simp [I, hvr, hvK]
  have hneg_eq : Finset.univ.filter (fun v => I.charge v < 0) = {r} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, I]
    split_ifs with hvr hvK
    · simp only [hvr, iff_true]; omega
    · simp [hvr]
    · simp [hvr]
  have hnz_eq : Finset.univ.filter (fun v => I.charge v ≠ 0) = K := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, I]
    split_ifs with hvr hvK
    · subst hvr; simp only [hr, iff_true]; omega
    · simp [hvK]
    · simp [hvK]
  have ⟨hprop, hemp⟩ := gp2p_zeroFamily_isProper I htot
  have hcores : numCores I.zeroFamily ∅ = K.card := by
    rw [numCores_empty_eq_card_terminals hprop.isDisjointnessCompliable hemp,
      gp2p_zero_terminals, hnz_eq]
  refine ⟨htot, by rw [hneg_eq, Finset.card_singleton], hcores, fun J => ?_⟩
  rw [gp2p_isFeasible_iff_zeroFamily I htot, isFeasibleCover_iff, isSteinerSpanning_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hcov a ha b hb
    have hreach_r : ∀ x ∈ K, (edgeGraph J).Reachable r x := by
      intro x hx
      by_cases hxr : x = r
      · subst hxr; exact .refl _
      · by_contra hnr
        let C := compVerts J ((edgeGraph J).connectedComponentMk x)
        have hrNotC : r ∉ C := fun hrC =>
          hnr (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hrC))
        have hposC : 0 < ∑ v ∈ C, I.charge v := by
          have hxC : x ∈ C := mem_compVerts_iff.mpr rfl
          rw [← Finset.add_sum_erase C I.charge hxC]
          have hxv : I.charge x = 1 := by simp [I, hxr, hx]
          have hnn : 0 ≤ ∑ v ∈ C.erase x, I.charge v := by
            refine Finset.sum_nonneg fun v hv => ?_
            have hvr : v ≠ r := fun h => hrNotC (h ▸ Finset.mem_of_mem_erase hv)
            simp only [I, hvr, ↓reduceIte]
            split_ifs <;> omega
          omega
        have hCF : C ∈ I.zeroFamily := (GP2PInstance.mem_zeroFamily_iff I).mpr (ne_of_gt hposC)
        obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) C hCF)
        obtain ⟨u, w, rfl, huC, hwC⟩ := edgeCoversSet_iff.mp hecov
        have hadj : (edgeGraph J).Adj u w := edgeGraph_adj_iff.mpr ⟨heJ, fun h => hwC (h ▸ huC)⟩
        exact hwC (mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
            (mem_compVerts_iff.mp huC)))
    exact (hreach_r a ha).symm.trans (hreach_r b hb)
  · intro hconn
    rw [coversFamily_iff]
    intro A hA
    rw [GP2PInstance.mem_zeroFamily_iff] at hA
    by_contra hnotcov
    have hAK_eq : ∑ v ∈ A, I.charge v = ∑ v ∈ A ∩ K, I.charge v := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun v _ hvAK => ?_
      have hvK : v ∉ K := fun h => hvAK (Finset.mem_inter.mpr ⟨‹_›, h⟩)
      have hvr : v ≠ r := fun h => hvK (h ▸ hr)
      simp [I, hvr, hvK]
    rw [hAK_eq] at hA
    by_cases hrA : r ∈ A
    · have hKsubA : K ⊆ A := fun x hx =>
        (mem_iff_of_reachable_of_not_covers hnotcov (hconn r hr x hx)).mp hrA
      have hinter : A ∩ K = K := Finset.inter_eq_right.mpr hKsubA
      rw [hinter, hsumK] at hA
      exact hA rfl
    · have hinter : A ∩ K = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxA hxK
        exact hrA ((mem_iff_of_reachable_of_not_covers hnotcov (hconn x hxK r hr)).mp hxA)
      rw [hinter, Finset.sum_empty] at hA
      exact hA rfl

end TheoremFptPtPPart2

section TheoremFptPtPPart3

variable {V : Type*}

/-- **Red–Blue characterization (`main.tex:1153-1155`)**: when every vertex charge lies in
`{-1, 0, |V|}`, a subgraph `J` is feasible for G-P2P iff `J ⊆ E(G)` and every red (`-1`) vertex
is reachable in `(V, J)` from some blue (`|V|`) vertex. -/
theorem gp2p_red_blue_feasible_iff [Fintype V]
    (I : GP2PInstance V)
    (hcharges : ∀ v, I.charge v = -1 ∨ I.charge v = 0 ∨ I.charge v = (Fintype.card V : ℤ))
    {J : Finset (Sym2 V)} :
    I.IsFeasible J ↔
      (∀ e ∈ J, e ∈ I.graph.edgeSet) ∧
      ∀ r ∈ Finset.univ.filter (fun v => I.charge v = -1),
        ∃ b ∈ Finset.univ.filter (fun v => I.charge v = (Fintype.card V : ℤ)),
          (edgeGraph J).Reachable r b := by
  classical
  rw [GP2PInstance.isFeasible_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hcomp r hr
    have hr_neg : I.charge r = -1 := (Finset.mem_filter.mp hr).2
    let C := compVerts J ((edgeGraph J).connectedComponentMk r)
    have hge := hcomp ((edgeGraph J).connectedComponentMk r)
    by_contra hno
    push Not at hno
    have hle_zero : ∀ v ∈ C, I.charge v ≤ 0 := by
      intro v hv
      rcases hcharges v with h1 | h0 | hn
      · omega
      · omega
      · exfalso
        have hreach : (edgeGraph J).Reachable r v :=
          (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hv)).symm
        exact hno v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hn⟩) hreach
    have hrC : r ∈ C := mem_compVerts_iff.mpr rfl
    rw [← Finset.add_sum_erase C I.charge hrC] at hge
    have hrest : ∑ v ∈ C.erase r, I.charge v ≤ 0 :=
      Finset.sum_nonpos fun v hv => hle_zero v (Finset.mem_of_mem_erase hv)
    linarith
  · intro hrb c
    let C := compVerts J c
    by_cases hred : ∃ r ∈ C, I.charge r = -1
    · obtain ⟨r, hrC, hr_neg⟩ := hred
      obtain ⟨b, hb_filt, hreach⟩ := hrb r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_neg⟩)
      have hb_val : I.charge b = (Fintype.card V : ℤ) := (Finset.mem_filter.mp hb_filt).2
      have hbC : b ∈ C := mem_compVerts_iff.mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hreach).symm.trans (mem_compVerts_iff.mp hrC))
      rw [← Finset.add_sum_erase C I.charge hbC, hb_val]
      have hge_neg1 : ∑ v ∈ C.erase b, (-1 : ℤ) ≤ ∑ v ∈ C.erase b, I.charge v := by
        refine Finset.sum_le_sum fun v _ => ?_
        rcases hcharges v with h1 | h0 | hn <;> omega
      rw [Finset.sum_const, nsmul_eq_mul] at hge_neg1
      have hcard_le : (C.erase b).card ≤ Fintype.card V :=
        (Finset.card_le_card (Finset.erase_subset b C)).trans (Finset.card_le_univ C)
      omega
    · push Not at hred
      refine Finset.sum_nonneg fun v hv => ?_
      rcases hcharges v with h1 | h0 | hn
      · exact (hred v hv h1).elim
      · omega
      · omega

/-- Per-block minimum Steiner tree cost connecting a nonempty subset `S ⊆ Red` to at least one
vertex `b ∈ Blue` in `G \ (Red \ S)` (`main.tex:1156-1160`), read directly from the single
all-subsets Dreyfus–Wagner table `dwAvoidCost G c Red`. -/
noncomputable def rbBlockCost [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (Red Blue S : Finset V) : Option ℝ :=
  optMinFinset Blue (fun b => dwAvoidCost G c Red S b)

/-- Exact `O*(3^|Red|)` subset DP for `{-1, 0, |V|}`-charge G-P2P (`main.tex:1156-1165`):
`rbDP ∅ = some 0`, and for nonempty `U ⊆ Red`,
`rbDP U = min_{∅ ≠ S ⊆ U} (rbBlockCost S + rbDP (U \ S))`. -/
noncomputable def rbDP [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (Red Blue U : Finset V) : Option ℝ :=
  if U = ∅ then some 0
  else
    optMinFinset (U.powerset.erase ∅).attach (fun S =>
      have hlt : (U \ S.1).card < U.card := by
        have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2
        have hne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1
        rw [Finset.card_sdiff_of_subset hsub]
        have hpos := hne.card_pos; have hle := Finset.card_le_card hsub; omega
      optAdd (rbBlockCost G c Red Blue S.1) (rbDP G c Red Blue (U \ S.1)))
termination_by U.card

theorem rbDP_sound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {Red Blue : Finset V} :
    ∀ {n : ℕ} {U : Finset V} {d : ℝ}, U.card = n → U ⊆ Red →
      rbDP G c Red Blue U = some d →
      ∃ J : Finset (Sym2 V),
        (∀ e ∈ J, e ∈ G.edgeSet) ∧
        (∀ r ∈ U, ∃ b ∈ Blue, (edgeGraph J).Reachable r b) ∧
        edgeSetCost c J ≤ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U d hcard hUR hd
    classical
    rw [rbDP] at hd
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, Option.some.injEq] at hd
      refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ hr => (Finset.notMem_empty _ hr).elim, by rw [edgeSetCost_empty, hd]⟩
    · simp only [hU0, ↓reduceIte] at hd
      obtain ⟨S, _, hSeq⟩ := exists_mem_of_optMinFinset_eq_some hd
      have hSU : S.1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2
      have hSne : S.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1
      cases h1 : rbBlockCost G c Red Blue S.1 with
      | none => rw [h1, optAdd_none_left] at hSeq; cases hSeq
      | some d₁ =>
        cases h2 : rbDP G c Red Blue (U \ S.1) with
        | none => rw [h1, h2, optAdd_none_right] at hSeq; cases hSeq
        | some d₂ =>
          rw [h1, h2, optAdd_some_some, Option.some.injEq] at hSeq
          obtain ⟨b₀, hb₀B, hdw_eq⟩ := exists_mem_of_optMinFinset_eq_some h1
          obtain ⟨H₁, hH₁_sp, hH₁_cost⟩ :=
            dwAvoidCost_sound hc rfl (hSU.trans hUR) hSne hdw_eq
          have hH₁_sp' := isSteinerSpanning_iff.mp hH₁_sp
          have hlt : (U \ S.1).card < n := by
            rw [Finset.card_sdiff_of_subset hSU]
            have := hSne.card_pos; have := Finset.card_le_card hSU; omega
          obtain ⟨H₂, hH₂_G, hH₂_rb, hH₂_cost⟩ :=
            ih (U \ S.1).card hlt rfl (Finset.sdiff_subset.trans hUR) h2
          have hsub_reach : ∀ {A : Finset (Sym2 V)}, A ⊆ H₁ ∪ H₂ →
              ∀ {x y : V}, (edgeGraph A).Reachable x y → (edgeGraph (H₁ ∪ H₂)).Reachable x y := by
            intro A hA x y ⟨p⟩
            exact ⟨p.map (SimpleGraph.Hom.ofLE (fun a b hab =>
              edgeGraph_adj_iff.mpr ⟨hA (edgeGraph_adj_iff.mp hab).1, hab.ne⟩))⟩
          refine ⟨H₁ ∪ H₂, fun e he => (Finset.mem_union.mp he).elim
              (fun h => (mem_deleteVertsGraph_edgeSet_iff.mp (hH₁_sp'.1 e h)).1) (hH₂_G e),
            fun r hrU => ?_, ?_⟩
          · by_cases hrS : r ∈ S.1
            · exact ⟨b₀, hb₀B, hsub_reach Finset.subset_union_left
                (hH₁_sp'.2 r (Finset.mem_insert_of_mem hrS) b₀ (Finset.mem_insert_self b₀ S.1))⟩
            · obtain ⟨b, hbB, hr⟩ := hH₂_rb r (Finset.mem_sdiff.mpr ⟨hrU, hrS⟩)
              exact ⟨b, hbB, hsub_reach Finset.subset_union_right hr⟩
          · have hu := edgeSetCost_union_le hc H₁ H₂
            linarith

theorem rbDP_complete [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {Red Blue : Finset V} :
    ∀ {n : ℕ} {U : Finset V} {J : Finset (Sym2 V)}, U.card = n → U ⊆ Red →
      (∀ e ∈ J, e ∈ (deleteVertsGraph G (Red \ U)).edgeSet) →
      (∀ r ∈ U, ∃ b ∈ Blue, (edgeGraph J).Reachable r b) →
      optLE (rbDP G c Red Blue U) (some (edgeSetCost c J)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U J hcard hUR hJG hJrb
    classical
    rw [rbDP]
    by_cases hU0 : U = ∅
    · subst hU0
      simp only [↓reduceIte, optLE_some_some]
      exact edgeSetCost_nonneg hc J
    · simp only [hU0, ↓reduceIte]
      obtain ⟨r₀, hr₀U⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
      let c₀ := (edgeGraph J).connectedComponentMk r₀
      let S : Finset V := compVerts J c₀ ∩ U
      let H : Finset (Sym2 V) := compEdges J c₀
      have hSU : S ⊆ U := Finset.inter_subset_right
      have hSne : S.Nonempty := ⟨r₀, Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, hr₀U⟩⟩
      obtain ⟨b₀, hb₀B, hr₀b₀⟩ := hJrb r₀ hr₀U
      have hb₀C : b₀ ∈ compVerts J c₀ :=
        mem_compVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr hr₀b₀).symm
      have hHsub : H ⊆ J := fun e he => (mem_compEdges_iff.mp he).1
      have hC_disj_RU : Disjoint (compVerts J c₀) (Red \ U) := by
        rw [Finset.disjoint_left]
        intro v hvC hvRU
        have hreach : (edgeGraph J).Reachable r₀ v :=
          (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hvC)).symm
        have hvr₀ : v ≠ r₀ := fun h => (Finset.mem_sdiff.mp hvRU).2 (h ▸ hr₀U)
        obtain ⟨e, heJ, hve⟩ := exists_edge_inc_of_reachable_ne hreach hvr₀
        exact (mem_deleteVertsGraph_edgeSet_iff.mp (hJG e heJ)).2 v hvRU hve
      have hH_sp : IsSteinerSpanning (deleteVertsGraph G (Red \ insert b₀ S)) (insert b₀ S) H := by
        refine isSteinerSpanning_iff.mpr ⟨fun e he => ?_, fun a ha b hb => ?_⟩
        · have heJ := hHsub he
          have heG := (mem_deleteVertsGraph_edgeSet_iff.mp (hJG e heJ)).1
          refine mem_deleteVertsGraph_edgeSet_iff.mpr ⟨heG, fun v hv hve => ?_⟩
          have hvC : v ∈ compVerts J c₀ := (mem_compEdges_iff.mp he).2 v hve
          have hvRed : v ∈ Red := (Finset.mem_sdiff.mp hv).1
          have hvNotS : v ∉ S := fun h =>
            (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)
          by_cases hvU : v ∈ U
          · exact hvNotS (Finset.mem_inter.mpr ⟨hvC, hvU⟩)
          · exact Finset.disjoint_left.mp hC_disj_RU hvC (Finset.mem_sdiff.mpr ⟨hvRed, hvU⟩)
        · have haC : a ∈ compVerts J c₀ := by
            rcases Finset.mem_insert.mp ha with rfl | haS
            · exact hb₀C
            · exact (Finset.mem_inter.mp haS).1
          have hbC : b ∈ compVerts J c₀ := by
            rcases Finset.mem_insert.mp hb with rfl | hbS
            · exact hb₀C
            · exact (Finset.mem_inter.mp hbS).1
          exact reachable_compEdges_local haC hbC
      have hdw_le := dwAvoidCost_complete hc rfl (hSU.trans hUR) hSne rfl hH_sp
      have hblk_le : optLE (rbBlockCost G c Red Blue S) (some (edgeSetCost c H)) :=
        optLE_trans (optMinFinset_le (a := b₀) hb₀B) hdw_le
      have hJdiff_G : ∀ e ∈ J \ H, e ∈ (deleteVertsGraph G (Red \ (U \ S))).edgeSet := by
        intro e he
        obtain ⟨heJ, heNotH⟩ := Finset.mem_sdiff.mp he
        have heDel := mem_deleteVertsGraph_edgeSet_iff.mp (hJG e heJ)
        refine mem_deleteVertsGraph_edgeSet_iff.mpr ⟨heDel.1, fun v hv hve => ?_⟩
        obtain ⟨hvRed, hvNotUS⟩ := Finset.mem_sdiff.mp hv
        by_cases hvU : v ∈ U
        · have hvS : v ∈ S := by
            by_contra hvNotS; exact hvNotUS (Finset.mem_sdiff.mpr ⟨hvU, hvNotS⟩)
          have hvC : v ∈ compVerts J c₀ := (Finset.mem_inter.mp hvS).1
          exact heNotH (mem_compEdges_iff.mpr ⟨heJ, fun w hwe => by
            induction e using Sym2.ind with
            | _ x y =>
              rw [Sym2.mem_iff] at hve hwe
              by_cases hxy : x = y
              · subst hxy; rcases hve with rfl | rfl <;> rcases hwe with rfl | rfl <;> exact hvC
              · have hadj : (edgeGraph J).Adj x y := edgeGraph_adj_iff.mpr ⟨heJ, hxy⟩
                have hEq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
                rcases hve with rfl | rfl <;> rcases hwe with rfl | rfl
                · exact hvC
                · exact mem_compVerts_iff.mpr (hEq.symm.trans (mem_compVerts_iff.mp hvC))
                · exact mem_compVerts_iff.mpr (hEq.trans (mem_compVerts_iff.mp hvC))
                · exact hvC⟩)
        · exact heDel.2 v (Finset.mem_sdiff.mpr ⟨hvRed, hvU⟩) hve
      have hJdiff_rb : ∀ r ∈ U \ S, ∃ b ∈ Blue, (edgeGraph (J \ H)).Reachable r b := by
        intro r hr
        obtain ⟨hrU, hrNotS⟩ := Finset.mem_sdiff.mp hr
        have hrNotC : r ∉ compVerts J c₀ := fun hrC =>
          hrNotS (Finset.mem_inter.mpr ⟨hrC, hrU⟩)
        obtain ⟨b, hbB, ⟨p⟩⟩ := hJrb r hrU
        refine ⟨b, hbB, ?_⟩
        have hlift : ∀ {y z : V} (q : (edgeGraph J).Walk y z),
            y ∉ compVerts J c₀ → (edgeGraph (J \ H)).Reachable y z := by
          intro y z q
          induction q with
          | nil => intro _; exact .refl _
          | @cons y₁ y₂ z₁ hy₁y₂ _ ihq =>
            intro hy₁NotC
            have hy₂NotC : y₂ ∉ compVerts J c₀ := fun hy₂C =>
              hy₁NotC (mem_compVerts_iff.mpr
                ((SimpleGraph.ConnectedComponent.eq.mpr hy₁y₂.reachable).trans
                  (mem_compVerts_iff.mp hy₂C)))
            have heNotH : s(y₁, y₂) ∉ H := fun heH =>
              hy₁NotC ((mem_compEdges_iff.mp heH).2 y₁ (Sym2.mem_mk_left y₁ y₂))
            have hadj' : (edgeGraph (J \ H)).Adj y₁ y₂ :=
              edgeGraph_adj_iff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨(edgeGraph_adj_iff.mp hy₁y₂).1, heNotH⟩, hy₁y₂.ne⟩
            exact hadj'.reachable.trans (ihq hy₂NotC)
        exact hlift p hrNotC
      have hlt : (U \ S).card < n := by
        rw [Finset.card_sdiff_of_subset hSU]
        have := hSne.card_pos; have := Finset.card_le_card hSU; omega
      have hrest := ih (U \ S).card hlt rfl (Finset.sdiff_subset.trans hUR) hJdiff_G hJdiff_rb
      have hSmem : S ∈ U.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hSne, Finset.mem_powerset.mpr hSU⟩
      have hmin := optMinFinset_le (a := ⟨S, hSmem⟩) (f := fun S' =>
        optAdd (rbBlockCost G c Red Blue S'.1) (rbDP G c Red Blue (U \ S'.1)))
        (Finset.mem_attach _ _)
      have hsplit : edgeSetCost c H + edgeSetCost c (J \ H) = edgeSetCost c J := by
        rw [← edgeSetCost_union_of_disjoint c Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hHsub]
      have hcomb := optLE_trans hmin (optAdd_mono hblk_le hrest)
      rwa [optAdd_some_some, hsplit] at hcomb

/-- Total DP transitions of `rbDP`: one all-subsets Dreyfus–Wagner pass on `Red`, scanning `Blue`
per block `S ⊆ Red`, plus the `3^|Red|` subset DP transitions. -/
def rbDPOps [Fintype V] [DecidableEq V] (Red Blue : Finset V) : ℕ :=
  dwTotalTransitions Red + Red.powerset.card * Blue.card +
    ∑ U ∈ Red.powerset, (U.powerset.erase ∅).card

/-- **Running-time bound for Theorem `t:fpt-ptp` Part (iii) (`main.tex:1158-1165`)**:
`rbDPOps Red Blue ≤ (|V| + 1) * 3^|Red| + (|V|^2 + |V|) * 2^|Red|` (`O*(3^τ)`). -/
theorem rbDP_ops_bound [Fintype V] [DecidableEq V] (Red Blue : Finset V) :
    rbDPOps Red Blue ≤
      (Fintype.card V + 1) * 3 ^ Red.card +
        ((Fintype.card V) ^ 2 + Fintype.card V) * 2 ^ Red.card := by
  unfold rbDPOps
  have h1 := dw_ops_bound Red
  have h2 : Red.powerset.card * Blue.card ≤ Fintype.card V * 2 ^ Red.card := by
    rw [Finset.card_powerset, mul_comm]
    exact Nat.mul_le_mul_right _ (Finset.card_le_univ Blue)
  have h3 : ∑ U ∈ Red.powerset, (U.powerset.erase ∅).card ≤ 3 ^ Red.card := by
    calc ∑ U ∈ Red.powerset, (U.powerset.erase ∅).card
        ≤ ∑ U ∈ Red.powerset, U.powerset.card :=
          Finset.sum_le_sum fun U _ => Finset.card_le_card (Finset.erase_subset _ _)
      _ = ∑ U ∈ Red.powerset, 2 ^ U.card :=
          Finset.sum_congr rfl fun U _ => Finset.card_powerset U
      _ = 3 ^ Red.card := sum_powerset_two_pow Red
  have hEq1 : Fintype.card V * 3 ^ Red.card + 3 ^ Red.card =
      (Fintype.card V + 1) * 3 ^ Red.card := by ring
  have hEq2 : (Fintype.card V) ^ 2 * 2 ^ Red.card + Fintype.card V * 2 ^ Red.card =
      ((Fintype.card V) ^ 2 + Fintype.card V) * 2 ^ Red.card := by ring
  omega

/-- **Theorem `t:fpt-ptp` Part (iii) (`main.tex:1143, 1152-1165`)**: for any G-P2P instance `I`
with nonnegative edge costs and charges in `{-1, 0, |V|}`, letting `Red = {v : b(v) = -1}`
(`|Red| = τ = |{v : b(v) < 0}|`) and `Blue = {v : b(v) = |V|}`, the subset DP `rbDP` solves `I`
exactly in `O*(3^τ)` DP transitions. -/
theorem theorem_fpt_gp2p_red_blue [Fintype V] [DecidableEq V]
    (I : GP2PInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hcharges : ∀ v, I.charge v = -1 ∨ I.charge v = 0 ∨ I.charge v = (Fintype.card V : ℤ))
    (hfeas : ∃ J : Finset (Sym2 V), I.IsFeasible J) :
    let Red := Finset.univ.filter (fun v => I.charge v = -1)
    let Blue := Finset.univ.filter (fun v => I.charge v = (Fintype.card V : ℤ))
    Red = Finset.univ.filter (fun v => I.charge v < 0) ∧
    (∃ d : ℝ, rbDP I.graph I.cost Red Blue Red = some d ∧
      ∃ J_opt : Finset (Sym2 V),
        I.IsFeasible J_opt ∧
        edgeSetCost I.cost J_opt = d ∧
        ∀ J' : Finset (Sym2 V), I.IsFeasible J' →
          edgeSetCost I.cost J_opt ≤ edgeSetCost I.cost J') ∧
    rbDPOps Red Blue ≤
      (Fintype.card V + 1) * 3 ^ Red.card +
        ((Fintype.card V) ^ 2 + Fintype.card V) * 2 ^ Red.card := by
  dsimp only
  let Red := Finset.univ.filter (fun v => I.charge v = -1)
  let Blue := Finset.univ.filter (fun v => I.charge v = (Fintype.card V : ℤ))
  have hRed_eq : Red = Finset.univ.filter (fun v => I.charge v < 0) := by
    ext v
    simp only [Red, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hcharges v with h1 | h0 | hn <;> omega
  have hG_eq : deleteVertsGraph I.graph (Red \ Red) = I.graph := by
    ext u v
    have h1 := mem_deleteVertsGraph_edgeSet_iff (G := I.graph) (D := Red \ Red) (e := s(u, v))
    rw [Finset.sdiff_self] at h1
    simpa [SimpleGraph.mem_edgeSet] using h1
  obtain ⟨J₀, hJ₀⟩ := hfeas
  obtain ⟨hJ₀G, hJ₀rb⟩ := (gp2p_red_blue_feasible_iff I hcharges).mp hJ₀
  have hle0 := rbDP_complete hc rfl Finset.Subset.rfl (by rwa [hG_eq]) hJ₀rb
  refine ⟨hRed_eq, ?_, rbDP_ops_bound Red Blue⟩
  cases hd : rbDP I.graph I.cost Red Blue Red with
  | none => rw [hd] at hle0; exact (optLE_none_some.mp hle0).elim
  | some d =>
    obtain ⟨J_opt, hOptG, hOptRb, hOptLe⟩ := rbDP_sound hc rfl Finset.Subset.rfl hd
    have hOptFeas : I.IsFeasible J_opt :=
      (gp2p_red_blue_feasible_iff I hcharges).mpr ⟨hOptG, hOptRb⟩
    have hge_d : d ≤ edgeSetCost I.cost J_opt := by
      have h := rbDP_complete hc rfl Finset.Subset.rfl (by rwa [hG_eq]) hOptRb
      rw [hd, optLE_some_some] at h; exact h
    refine ⟨d, rfl, J_opt, hOptFeas, le_antisymm hOptLe hge_d, fun J' hJ' => ?_⟩
    obtain ⟨hJ'G, hJ'rb⟩ := (gp2p_red_blue_feasible_iff I hcharges).mp hJ'
    have h := rbDP_complete hc rfl Finset.Subset.rfl (by rwa [hG_eq]) hJ'rb
    rw [hd, optLE_some_some] at h
    exact hOptLe.trans h

end TheoremFptPtPPart3

end

end Papers.arxiv_2512_20180
