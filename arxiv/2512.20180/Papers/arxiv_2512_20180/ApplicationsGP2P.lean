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

public import Papers.arxiv_2512_20180.SpiderApprox
public import Papers.arxiv_2512_20180.DegreeBoundedIR
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Applications of Theorem `t:main`: Graph Deletion and G-P2P

Formalization of vertex-deletion reduction (`main.tex:302-303`) and Section 4.1 G-P2P results
(`main.tex:668-782`, Theorem `t:P2P` at `main.tex:334-339`) of `arXiv:2512.20180`:

* `deleteVertsGraph` and `isRestrictedCover_iff_deleteVerts`: reducing restricted halo covers to
  covering halo families on `G \ (T \ {t})`.
* **Lemma `l:P2P`** (`main.tex:709-727`): disjointness-compliability, contraction, single-core
  Quota Tree equivalence, and `(α + max α 2 * log τ)`-approximation for G-P2P.
* **Algorithm `alg:ptp` and Lemma `l:GP2P`** (`main.tex:736-780`): auxiliary zero-charge proper
  instance on `Option V`, unconditional `(2, +2)` degree-bounded proper cover via
  `exists_degreeBounded_proper_cover`, and `(2 + α + max α 2 * log (p* + 2))`-approximation.
* **Theorem `t:P2P`** (`main.tex:334-339`, `782`): specializing `α = 3` (Quota Tree `[Garg3, JMP]`)
  to obtain `3 * (log τ + 1)` and `2 + 3 * (log (b(V) + 2) + 1)` approximations.

## Main definitions

* `deleteVertsGraph`: graph obtained by deleting all edges incident to a forbidden vertex set `D`.
* `GP2PInstance.contract`, `GP2PInstance.haloQuotaTree`, `GP2PInstance.auxZeroInstance`.

## Main results

* `isRestrictedCover_iff_deleteVerts`: equivalence between restricted covers and covers in
  `deleteVertsGraph`.
* `gp2p_isDisjointnessCompliable`, `gp2p_zeroFamily_isProper`.
* `lemma_P2P_approx`, `lemma_GP2P_approx`, `theorem_P2P_approx`: Lemma `l:P2P`, Lemma `l:GP2P`,
  and Theorem `t:P2P`.
-/

namespace Papers.arxiv_2512_20180

public section

section GraphDeletion

variable {V : Type*}

/-- Graph obtained from `G` by deleting all edges incident to vertices in `D`
(`main.tex:302-303`). -/
def deleteVertsGraph (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ D ∧ v ∉ D
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

theorem mem_deleteVertsGraph_edgeSet_iff {G : SimpleGraph V} {D : Finset V} {e : Sym2 V} :
    e ∈ (deleteVertsGraph G D).edgeSet ↔ e ∈ G.edgeSet ∧ ∀ v ∈ D, v ∉ e := by
  induction e using Sym2.ind with
  | _ u v =>
    change (G.Adj u v ∧ u ∉ D ∧ v ∉ D) ↔ G.Adj u v ∧ ∀ w ∈ D, w ∉ s(u, v)
    simp only [Sym2.mem_iff]
    constructor
    · rintro ⟨h, hu, hv⟩
      refine ⟨h, fun w hw hEq => ?_⟩
      rcases hEq with rfl | rfl
      · exact hu hw
      · exact hv hw
    · rintro ⟨h, hall⟩
      exact ⟨h, fun hu => hall u hu (Or.inl rfl), fun hv => hall v hv (Or.inr rfl)⟩

/-- If `v ≠ t` is reachable from `t` in `edgeGraph R`, then some edge of `R` is incident to `v`. -/
theorem exists_edge_inc_of_reachable_ne {R : Finset (Sym2 V)} {t v : V}
    (hr : (edgeGraph R).Reachable t v) (hne : v ≠ t) : ∃ e ∈ R, v ∈ e := by
  obtain ⟨p⟩ := hr
  have haux : ∀ {x y : V} (q : (edgeGraph R).Walk x y), y ≠ x → ∃ u, (edgeGraph R).Adj u y := by
    intro x y q
    induction q with
    | nil => intro h; exact (h rfl).elim
    | @cons a b d hab r ih =>
      intro hne'
      cases r with
      | nil => exact ⟨a, hab⟩
      | cons _ _ =>
        by_cases hbd : d = b
        · subst hbd
          exact ⟨a, hab⟩
        · exact ih hbd
  obtain ⟨u, hadj⟩ := haux p hne
  exact ⟨s(u, v), (edgeGraph_adj_iff.mp hadj).1, Sym2.mem_mk_right u v⟩

theorem isRestrictedCover_iff_deleteVerts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ)
    (hempty : (∅ : Finset V) ∉ ℱ) {t : V} {R : Finset (Sym2 V)} :
    IsRestrictedCover G ℱ {t} R ↔
      IsFeasibleCover (deleteVertsGraph G ((terminals ℱ).erase t)) (haloFamily ℱ {t}) R := by
  rw [isRestrictedCover_iff, isFeasibleCover_iff, isFeasibleCover_iff]
  constructor
  · rintro ⟨⟨hRG, hRcov⟩, hRavoid⟩
    refine ⟨fun e he => mem_deleteVertsGraph_edgeSet_iff.mpr ⟨hRG e he, fun v hv => ?_⟩, hRcov⟩
    obtain ⟨hvt, hvT⟩ := Finset.mem_erase.mp hv
    have hcore : IsCore ℱ {v} := (isCore_singleton_iff hempty).mpr hvT
    have hne : ({v} : Finset V) ≠ {t} := fun h => hvt (Finset.singleton_injective h)
    exact hRavoid e he {v} hcore hne v (Finset.mem_singleton_self v)
  · rintro ⟨hRdel, hRcov⟩
    refine ⟨⟨fun e he => (mem_deleteVertsGraph_edgeSet_iff.mp (hRdel e he)).1, hRcov⟩,
      fun e he C' hC' hne v hvC' => ?_⟩
    obtain ⟨u, rfl, huT⟩ := core_eq_singleton hℱ hempty hC'
    have hvu : v = u := Finset.mem_singleton.mp hvC'
    subst hvu
    have hvt : v ≠ t := fun h => hne (by rw [h])
    exact (mem_deleteVertsGraph_edgeSet_iff.mp (hRdel e he)).2 v (Finset.mem_erase.mpr ⟨hvt, huT⟩)

end GraphDeletion

section GP2PApplications

universe u
variable {V : Type u}

/-- **Lemma `l:P2P` (part 1)** (`main.tex:710`): the G-P2P family `{A : b(A) < 0}` is
disjointness-compliable and does not contain `∅`. -/
theorem gp2p_isDisjointnessCompliable [DecidableEq V] (I : GP2PInstance V) :
    IsDisjointnessCompliable I.family ∧ (∅ : Finset V) ∉ I.family := by
  refine ⟨?_, ?_⟩
  · rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    simp only [GP2PInstance.mem_family_iff] at hA ⊢
    have hsum : ∑ v ∈ A', I.charge v + ∑ v ∈ A \ A', I.charge v = ∑ v ∈ A, I.charge v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    by_cases h1 : ∑ v ∈ A', I.charge v < 0
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · rw [GP2PInstance.mem_family_iff]; simp

/-- The terminals of a G-P2P instance are exactly the vertices with negative charge. -/
theorem gp2p_terminals [Fintype V] (I : GP2PInstance V) :
    terminals I.family = Finset.univ.filter (fun v => I.charge v < 0) := by
  ext v
  rw [mem_terminals_iff, GP2PInstance.mem_family_iff, Finset.mem_filter]
  simp

/-- The number of initial cores `τ` of a G-P2P instance equals `|{v : b(v) < 0}|`. -/
theorem gp2p_numCores_empty [Fintype V] (I : GP2PInstance V) :
    numCores I.family ∅ = (Finset.univ.filter (fun v => I.charge v < 0)).card := by
  classical
  have ⟨hdc, hemp⟩ := gp2p_isDisjointnessCompliable I
  rw [numCores_empty_eq_card_terminals hdc hemp, gp2p_terminals]

/-- Sum of charges over `uncontract J B` equals the sum of component charges over `B`. -/
private theorem sum_uncontract_charge [Fintype V] (I : GP2PInstance V) (J : Finset (Sym2 V))
    (B : Finset (edgeGraph J).ConnectedComponent) :
    ∑ v ∈ uncontract J B, I.charge v = ∑ c ∈ B, ∑ v ∈ compVerts J c, I.charge v := by
  classical
  have hEq : uncontract J B = B.biUnion (compVerts J) := by
    ext v
    simp only [mem_uncontract_iff, Finset.mem_biUnion, mem_compVerts_iff]
    exact ⟨fun hv => ⟨(edgeGraph J).connectedComponentMk v, hv, rfl⟩,
      fun ⟨c, hc, hEq⟩ => hEq ▸ hc⟩
  rw [hEq, Finset.sum_biUnion]
  intro c₁ _ c₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((mem_compVerts_iff.mp hv₁).symm.trans (mem_compVerts_iff.mp hv₂))

/-- A subgraph `J` is feasible for G-P2P iff it is a feasible `I.family`-cover. -/
theorem gp2p_isFeasible_iff_isFeasibleCover [Fintype V] (I : GP2PInstance V)
    {J : Finset (Sym2 V)} :
    I.IsFeasible J ↔ IsFeasibleCover I.graph I.family J := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  rw [GP2PInstance.isFeasible_iff, isFeasibleCover_iff]
  refine and_congr_right fun _ => ?_
  have ⟨hdc, hemp⟩ := gp2p_isDisjointnessCompliable I
  rw [← numCores_eq_zero_iff_coversFamily hdc hemp J, numCores_eq_ncard_comp_mem hdc hemp J]
  rw [Set.ncard_eq_zero]
  constructor
  · intro hcomp
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, GP2PInstance.mem_family_iff]
    linarith [hcomp c]
  · intro hempSet c
    by_contra hlt
    push Not at hlt
    have hc_mem : c ∈ {c : (edgeGraph J).ConnectedComponent | compVerts J c ∈ I.family} :=
      (GP2PInstance.mem_family_iff I).mpr hlt
    rw [hempSet] at hc_mem
    exact hc_mem

/-- The contracted residual G-P2P instance on `(edgeGraph J).ConnectedComponent`
(`main.tex:230-233`, `main.tex:720`). -/
noncomputable def GP2PInstance.contract [Fintype V] (I : GP2PInstance V) (J : Finset (Sym2 V)) :
    GP2PInstance (edgeGraph J).ConnectedComponent where
  graph := contractGraph I.graph J
  cost := contractCost I.graph I.cost J
  charge := fun c => ∑ v ∈ compVerts J c, I.charge v

theorem gp2p_residualFamily_eq [Fintype V] (I : GP2PInstance V) (J : Finset (Sym2 V)) :
    residualFamily I.family J = (I.contract J).family := by
  ext B
  rw [mem_residualFamily_iff, GP2PInstance.mem_family_iff, GP2PInstance.mem_family_iff]
  change (∑ v ∈ uncontract J B, I.charge v) < 0 ↔
    (∑ c ∈ B, ∑ v ∈ compVerts J c, I.charge v) < 0
  rw [sum_uncontract_charge]

/-- The single-core Quota Tree instance associated to a negative node `t` of a G-P2P instance
(`main.tex:721-724`). -/
noncomputable def GP2PInstance.haloQuotaTree [Fintype V] [DecidableEq V] (I : GP2PInstance V)
    (t : V) : QuotaTreeInstance V where
  graph := deleteVertsGraph I.graph ((terminals I.family).erase t)
  cost := I.cost
  root := t
  charge := fun v => if 0 < I.charge v then (I.charge v).toNat else 0
  quota := (-I.charge t).toNat

/-- Restricted halo-cover equivalence for G-P2P (`main.tex:722-724`): for any negative vertex `t`,
`R` is a restricted `I.family({t})`-cover iff `R` is a feasible solution to `I.haloQuotaTree t`. -/
theorem gp2p_restricted_iff_quotaTree [Fintype V] [DecidableEq V] (I : GP2PInstance V)
    {t : V} (ht : I.charge t < 0) {R : Finset (Sym2 V)} :
    IsRestrictedCover I.graph I.family {t} R ↔ (I.haloQuotaTree t).IsFeasible R := by
  have ⟨hdc, hemp⟩ := gp2p_isDisjointnessCompliable I
  rw [isRestrictedCover_iff_deleteVerts hdc hemp, isFeasibleCover_iff,
    QuotaTreeInstance.isFeasible_iff]
  refine and_congr_right fun hRdel => ?_
  have hcomp_avoid : ∀ v ∈ compVerts R ((edgeGraph R).connectedComponentMk t),
      v ≠ t → 0 ≤ I.charge v := by
    intro v hv hvt
    have hreach : (edgeGraph R).Reachable t v :=
      (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hv)).symm
    obtain ⟨e, heR, hve⟩ := exists_edge_inc_of_reachable_ne hreach hvt
    by_contra hneg; push Not at hneg
    have hv_in : v ∈ (terminals I.family).erase t :=
      Finset.mem_erase.mpr ⟨hvt,
        by rw [gp2p_terminals]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩⟩
    exact (mem_deleteVertsGraph_edgeSet_iff.mp (hRdel e heR)).2 v hv_in hve
  have hpos_sum_eq : ∀ A : Finset V, t ∈ A → (∀ v ∈ A, v ≠ t → 0 ≤ I.charge v) →
      ((∑ v ∈ A, if 0 < I.charge v then (I.charge v).toNat else 0 : ℕ) : ℤ) =
        ∑ v ∈ A, I.charge v - I.charge t := by
    intro A htA hnn
    rw [← Finset.add_sum_erase A I.charge htA, ← Finset.add_sum_erase A _ htA]
    have ht_notpos : ¬ (0 < I.charge t) := by omega
    simp only [ht_notpos, ↓reduceIte, zero_add, add_sub_cancel_left]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvt : v ≠ t := (Finset.mem_erase.mp hv).1
    have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
    have hv0 : 0 ≤ I.charge v := hnn v hvA hvt
    by_cases hvp : 0 < I.charge v
    · simp only [hvp, ↓reduceIte]; exact Int.toNat_of_nonneg hv0
    · have hvz : I.charge v = 0 := by omega
      simp [hvz]
  have ht_in_comp : t ∈ compVerts R ((edgeGraph R).connectedComponentMk t) :=
    mem_compVerts_iff.mpr rfl
  constructor
  · intro hcov
    let C := compVerts R ((edgeGraph R).connectedComponentMk t)
    have hC_ge0 : 0 ≤ ∑ v ∈ C, I.charge v := by
      by_contra hneg; push Not at hneg
      have hChalo : C ∈ haloFamily I.family {t} := by
        refine mem_haloFamily_iff.mpr ⟨(GP2PInstance.mem_family_iff I).mpr hneg,
          fun C' hC' hne hsub => ?_⟩
        obtain ⟨u, rfl, huT⟩ := core_eq_singleton hdc hemp hC'
        rw [gp2p_terminals] at huT
        have hu_neg : I.charge u < 0 := (Finset.mem_filter.mp huT).2
        have hut : u ≠ t := fun h => hne (by rw [h])
        have huC : u ∈ C := hsub (Finset.mem_singleton_self u)
        linarith [hcomp_avoid u huC hut]
      obtain ⟨e, heR, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) C hChalo)
      obtain ⟨u, w, rfl, huC, hwC⟩ := edgeCoversSet_iff.mp hecov
      have huw_ne : u ≠ w := fun h => hwC (h ▸ huC)
      have hadj : (edgeGraph R).Adj u w := edgeGraph_adj_iff.mpr ⟨heR, huw_ne⟩
      have hEq : (edgeGraph R).connectedComponentMk u = (edgeGraph R).connectedComponentMk w :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      exact hwC (mem_compVerts_iff.mpr (hEq.symm.trans (mem_compVerts_iff.mp huC)))
    change (-I.charge t).toNat ≤ ∑ v ∈ C, if 0 < I.charge v then (I.charge v).toNat else 0
    have hcast := hpos_sum_eq C ht_in_comp hcomp_avoid
    have hqt : ((-I.charge t).toNat : ℤ) = -I.charge t := Int.toNat_of_nonneg (by omega)
    rw [← Int.ofNat_le, hqt, hcast]
    omega
  · intro hqt
    change (-I.charge t).toNat ≤
      ∑ v ∈ compVerts R ((edgeGraph R).connectedComponentMk t),
        if 0 < I.charge v then (I.charge v).toNat else 0 at hqt
    rw [coversFamily_iff]
    intro A hA
    obtain ⟨hAF, hAno⟩ := mem_haloFamily_iff.mp hA
    rw [GP2PInstance.mem_family_iff] at hAF
    have hA_avoid : ∀ v ∈ A, v ≠ t → 0 ≤ I.charge v := by
      intro v hvA hvt
      by_contra hneg; push Not at hneg
      have hvT : v ∈ terminals I.family := by
        rw [gp2p_terminals]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩
      have hcore : IsCore I.family {v} := (isCore_singleton_iff hemp).mpr hvT
      have hne : ({v} : Finset V) ≠ {t} := fun h => hvt (Finset.singleton_injective h)
      exact hAno {v} hcore hne (Finset.singleton_subset_iff.mpr hvA)
    have htA : t ∈ A := by
      by_contra hnt
      have hge0 : 0 ≤ ∑ v ∈ A, I.charge v :=
        Finset.sum_nonneg fun v hv => hA_avoid v hv (fun h => hnt (h ▸ hv))
      omega
    by_contra hnotcov
    have hCsubA : compVerts R ((edgeGraph R).connectedComponentMk t) ⊆ A := by
      intro w hw
      have hr : (edgeGraph R).Reachable t w :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw)).symm
      exact (mem_iff_of_reachable_of_not_covers hnotcov hr).mp htA
    have hle_sum : (∑ v ∈ compVerts R ((edgeGraph R).connectedComponentMk t),
          if 0 < I.charge v then (I.charge v).toNat else 0) ≤
        ∑ v ∈ A, if 0 < I.charge v then (I.charge v).toNat else 0 :=
      Finset.sum_le_sum_of_subset hCsubA
    have hcastA := hpos_sum_eq A htA hA_avoid
    have hqt_z : ((-I.charge t).toNat : ℤ) = -I.charge t := Int.toNat_of_nonneg (by omega)
    have hle_z : ((-I.charge t).toNat : ℤ) ≤
        ((∑ v ∈ A, if 0 < I.charge v then (I.charge v).toNat else 0 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (hqt.trans hle_sum)
    rw [hqt_z, hcastA] at hle_z
    omega

/-- **Lemma `l:P2P`** (`main.tex:709-727`): given any `α`-approximate Quota Tree algorithm
(`α ≥ 1`; in particular `α = 3` from `[Garg3, JMP]`), Algorithm `alg:a` solves G-P2P with
approximation ratio `α + max α 2 * Real.log τ` (which equals `3 * (Real.log τ + 1)` for `α = 3`),
where `τ = |{v : b(v) < 0}|`. -/
theorem lemma_P2P_approx [Fintype V] {α : ℝ} (hα : 1 ≤ α)
    (qtAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg Q) ≤ α * edgeSetCost Q.cost R)
    (I : GP2PInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hfeas : ∃ J : Finset (Sym2 V), I.IsFeasible J) :
    ∃ J_out : Finset (Sym2 V),
      I.IsFeasible J_out ∧
      ∀ J_opt : Finset (Sym2 V), I.IsFeasible J_opt →
        edgeSetCost I.cost J_out ≤
          (α + max α 2 * Real.log ((Finset.univ.filter (fun v => I.charge v < 0)).card : ℝ)) *
            edgeSetCost I.cost J_opt := by
  classical
  have ⟨hdc, hemp⟩ := gp2p_isDisjointnessCompliable I
  let haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily I.family J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent) :=
    fun J c₀ _ =>
      let _ : Fintype (edgeGraph J).ConnectedComponent :=
        Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
      qtAlg ((I.contract J).haloQuotaTree c₀)
  have hhalo : ∀ (J : Finset (Sym2 V)) (_hJG : ∀ e ∈ J, e ∈ I.graph.edgeSet)
      (c₀ : (edgeGraph J).ConnectedComponent)
      (hc₀ : IsCore (residualFamily I.family J) {c₀}),
      (∃ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R) →
      IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀}
        (haloAlg J c₀ hc₀) ∧
      ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J) {c₀} R →
        edgeSetCost (contractCost I.graph I.cost J) (haloAlg J c₀ hc₀) ≤
          α * edgeSetCost (contractCost I.graph I.cost J) R := by
    intro J _ c₀ hc₀ hex
    let _ : Fintype (edgeGraph J).ConnectedComponent :=
      Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
    have hc₀_neg : (I.contract J).charge c₀ < 0 := by
      have hmem := hc₀.mem
      rw [gp2p_residualFamily_eq, GP2PInstance.mem_family_iff, Finset.sum_singleton] at hmem
      exact hmem
    have hiff : ∀ R, IsRestrictedCover (contractGraph I.graph J) (residualFamily I.family J)
        {c₀} R ↔ ((I.contract J).haloQuotaTree c₀).IsFeasible R := by
      intro R
      rw [gp2p_residualFamily_eq]
      exact gp2p_restricted_iff_quotaTree (I.contract J) hc₀_neg
    have hqt_feas : ∃ R, ((I.contract J).haloQuotaTree c₀).IsFeasible R := by
      obtain ⟨R, hR⟩ := hex; exact ⟨R, (hiff R).mp hR⟩
    have hspec := hqt ((I.contract J).haloQuotaTree c₀) (contractCost_nonneg hc J) hqt_feas
    exact ⟨(hiff _).mpr hspec.1, fun R hR => hspec.2 R ((hiff R).mp hR)⟩
  have hfeas' : ∃ J, IsFeasibleCover I.graph I.family J := by
    obtain ⟨J, hJ⟩ := hfeas; exact ⟨J, (gp2p_isFeasible_iff_isFeasibleCover I).mp hJ⟩
  obtain ⟨hOut_cov, hOut_le⟩ := spiderCoveringAlg_approx hc hdc hemp hα haloAlg hhalo hfeas'
  refine ⟨spiderCoveringAlg I.graph I.cost hc I.family haloAlg,
    (gp2p_isFeasible_iff_isFeasibleCover I).mpr hOut_cov, fun J_opt hJ_opt => ?_⟩
  rw [← gp2p_numCores_empty I]
  exact hOut_le J_opt ((gp2p_isFeasible_iff_isFeasibleCover I).mp hJ_opt)

/-- Auxiliary zero-charge G-P2P instance on `Option V` constructed in Step 1 of Algorithm `alg:ptp`
(`main.tex:756-758`): `none` is the new node `s` with charge `-b(V)`, connected by cost-0 edges to
every `some v` with `b(v) > 0`. -/
def GP2PInstance.auxZeroInstance [Fintype V] (I : GP2PInstance V) : GP2PInstance (Option V) where
  graph :=
    { Adj := fun x y => match x, y with
        | some u, some v => I.graph.Adj u v
        | none, some v => 0 < I.charge v
        | some u, none => 0 < I.charge u
        | none, none => False
      symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
      loopless := ⟨fun x h => by cases x <;> simp_all⟩ }
  cost := fun e =>
    Quot.liftOn e (fun p => match p with
      | (some u, some v) => I.cost s(u, v)
      | _ => 0) (fun p q h => by
        cases h with
        | refl => rfl
        | swap a b => cases a <;> cases b <;> simp [Sym2.eq_swap])
  charge := fun x => match x with
    | none => -I.totalCharge
    | some v => I.charge v

theorem gp2p_auxZero_totalCharge [Fintype V] (I : GP2PInstance V) :
    I.auxZeroInstance.totalCharge = 0 := by
  rw [GP2PInstance.totalCharge_eq, Fintype.sum_option]
  simp [GP2PInstance.auxZeroInstance, GP2PInstance.totalCharge_eq]

theorem gp2p_zeroFamily_isProper {W : Type*} [Fintype W] [DecidableEq W]
    (I : GP2PInstance W) (htot : I.totalCharge = 0) :
    IsProper I.zeroFamily ∧ (∅ : Finset W) ∉ I.zeroFamily := by
  rw [isProper_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isDisjointnessCompliable_iff]
    intro A A' hA hsub
    simp only [GP2PInstance.mem_zeroFamily_iff] at hA ⊢
    have hsum : ∑ v ∈ A', I.charge v + ∑ v ∈ A \ A', I.charge v = ∑ v ∈ A, I.charge v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    by_cases h1 : ∑ v ∈ A', I.charge v ≠ 0
    · exact Or.inl h1
    · push Not at h1; exact Or.inr (by omega)
  · rw [isSymmetric_iff]
    intro A hA
    simp only [GP2PInstance.mem_zeroFamily_iff] at hA ⊢
    have hsum : ∑ v ∈ A, I.charge v + ∑ v ∈ Aᶜ, I.charge v = I.totalCharge := by
      rw [GP2PInstance.totalCharge_eq, ← Finset.sum_union disjoint_compl_right,
        Finset.union_compl]
    omega
  · rw [GP2PInstance.mem_zeroFamily_iff]; simp

/-- **Lemma `l:GP2P` (`main.tex:736-780`)**: using our unconditional `(2, +2)` degree-bounded
proper cover theorem (`exists_degreeBounded_proper_cover`) in Algorithm `alg:ptp` plus any
`α`-approximate Quota Tree algorithm (`α ≥ 1`), for any G-P2P instance `I` with `b(V) > 0` and
optimal solution `J*` having `p*` positive-charge components (`p* ≤ b(V)`), Algorithm `alg:ptp`
produces a feasible solution `J` of cost at most
`(2 + (α + max α 2 * Real.log (p* + 2))) * c(J*)`. -/
theorem lemma_GP2P_approx [Fintype V] {α : ℝ} (hα : 1 ≤ α)
    (qtAlg : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg Q) ≤ α * edgeSetCost Q.cost R)
    (I : GP2PInstance V) (hc : ∀ e, 0 ≤ I.cost e) (hpos : 0 < I.totalCharge)
    {J_opt : Finset (Sym2 V)} (hopt_feas : I.IsFeasible J_opt) :
    let p_star : ℕ :=
      {c : (edgeGraph J_opt).ConnectedComponent | 0 < ∑ v ∈ compVerts J_opt c, I.charge v}.ncard
    p_star ≤ I.totalCharge.toNat ∧
    ∃ J_out : Finset (Sym2 V),
      I.IsFeasible J_out ∧
      edgeSetCost I.cost J_out ≤
        (2 + (α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ))) * edgeSetCost I.cost J_opt := by
  classical
  let _ : Fintype (edgeGraph J_opt).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J_opt))
  let PosComps : Finset (edgeGraph J_opt).ConnectedComponent :=
    Finset.univ.filter (fun c => 0 < ∑ v ∈ compVerts J_opt c, I.charge v)
  have hp_eq : {c : (edgeGraph J_opt).ConnectedComponent |
      0 < ∑ v ∈ compVerts J_opt c, I.charge v}.ncard = PosComps.card := by
    rw [← Set.ncard_coe_finset PosComps]
    congr 1; ext c; simp [PosComps]
  dsimp only
  rw [hp_eq]
  let p_star : ℕ := PosComps.card
  obtain ⟨hopt_G, hopt_comp⟩ := (GP2PInstance.isFeasible_iff I).mp hopt_feas
  -- 1. Prove `p_star ≤ I.totalCharge.toNat`
  have hsum_all : ∑ c : (edgeGraph J_opt).ConnectedComponent,
      ∑ v ∈ compVerts J_opt c, I.charge v = I.totalCharge := by
    have hEq := sum_uncontract_charge I J_opt Finset.univ
    have huniv : uncontract J_opt (Finset.univ : Finset (edgeGraph J_opt).ConnectedComponent) =
        Finset.univ := by ext v; simp [mem_uncontract_iff]
    rw [huniv] at hEq
    rw [GP2PInstance.totalCharge_eq]
    exact hEq.symm
  have hp_le_tot : p_star ≤ I.totalCharge.toNat := by
    have h1 : (p_star : ℤ) ≤ ∑ c ∈ PosComps, ∑ v ∈ compVerts J_opt c, I.charge v := by
      calc (p_star : ℤ) = ∑ _c ∈ PosComps, (1 : ℤ) := by simp [p_star]
        _ ≤ ∑ c ∈ PosComps, ∑ v ∈ compVerts J_opt c, I.charge v :=
            Finset.sum_le_sum fun c hc => by have := (Finset.mem_filter.mp hc).2; omega
    have h2 : ∑ c ∈ PosComps, ∑ v ∈ compVerts J_opt c, I.charge v ≤ I.totalCharge := by
      rw [← hsum_all]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ PosComps)
        fun c _ _ => hopt_comp c
    omega
  refine ⟨hp_le_tot, ?_⟩
  -- 2. Lift `J_opt` to `J_aux` on `Option V` with `edgeDeg J_aux none = p_star`
  have hpick_pos : ∀ c ∈ PosComps, ∃ v ∈ compVerts J_opt c, 0 < I.charge v := by
    intro c hc
    by_contra hno; push Not at hno
    have hle0 : ∑ v ∈ compVerts J_opt c, I.charge v ≤ 0 := Finset.sum_nonpos hno
    have hgt0 := (Finset.mem_filter.mp hc).2
    omega
  let I_aux := I.auxZeroInstance
  let liftJ : Finset (Sym2 (Option V)) := J_opt.image (Sym2.map some)
  let starEdges : Finset (Sym2 (Option V)) :=
    PosComps.attach.image (fun c => s((none : Option V), some (hpick_pos c.1 c.2).choose))
  let J_aux : Finset (Sym2 (Option V)) := liftJ ∪ starEdges
  have hc_aux_nn : ∀ e, 0 ≤ I_aux.cost e := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | none => cases y <;> exact le_rfl
      | some u =>
        cases y with
        | none => exact le_rfl
        | some v => exact hc s(u, v)
  have hJ_aux_G : ∀ e ∈ J_aux, e ∈ I_aux.graph.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h1
      induction e₀ using Sym2.ind with
      | _ u v => exact hopt_G s(u, v) he₀
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h2
      exact (hpick_pos c.1 c.2).choose_spec.2
  have hJ_aux_cost : edgeSetCost I_aux.cost J_aux = edgeSetCost I.cost J_opt := by
    have hdisj : Disjoint liftJ starEdges := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp h2
      induction e₀ using Sym2.ind with
      | _ u v =>
        change s((none : Option V), some _) = s(some u, some v) at hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, Finset.sum_union hdisj]
    have hstar0 : ∑ e ∈ starEdges, I_aux.cost e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
      rfl
    rw [hstar0, add_zero, Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => rfl
    · intro e₁ _ e₂ _ hEq
      exact Sym2.map.injective (Option.some_injective V) hEq
  have hJ_aux_deg : edgeDeg J_aux none = p_star := by
    rw [edgeDeg_eq_card]
    have hfilt : J_aux.filter (fun e => (none : Option V) ∈ e) = starEdges := by
      ext e
      simp only [J_aux, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hnone⟩
        · obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp h1
          induction e₀ using Sym2.ind with
          | _ u v => simp at hnone
        · exact h2
      · intro h2
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨Or.inr h2, Sym2.mem_mk_left _ _⟩
    rw [hfilt, Finset.card_image_of_injective]
    · simp [p_star]
    · intro c₁ c₂ hEq
      rw [Sym2.eq_iff] at hEq
      have hvEq : (hpick_pos c₁.1 c₁.2).choose = (hpick_pos c₂.1 c₂.2).choose := by
        rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
        · exact Option.some_injective V h
        · simp at h
      have h1 := mem_compVerts_iff.mp (hpick_pos c₁.1 c₁.2).choose_spec.1
      have h2 := mem_compVerts_iff.mp (hvEq ▸ (hpick_pos c₂.1 c₂.2).choose_spec.1)
      exact Subtype.ext (h1.symm.trans h2)
  have hJ_aux_cov : CoversFamily I_aux.zeroFamily J_aux := by
    rw [coversFamily_iff]
    intro A hA
    rw [GP2PInstance.mem_zeroFamily_iff] at hA
    by_contra hnotcov
    have hlift_reach : ∀ u v : V, (edgeGraph J_opt).Reachable u v →
        (edgeGraph J_aux).Reachable (some u) (some v) := by
      intro u v ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        have hmem : s(some a, some b) ∈ J_aux :=
          Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨s(a, b), (edgeGraph_adj_iff.mp hab).1, rfl⟩)
        have hadj : (edgeGraph J_aux).Adj (some a) (some b) :=
          edgeGraph_adj_iff.mpr ⟨hmem, fun h => hab.ne (Option.some_injective V h)⟩
        exact hadj.reachable.trans ih
    have hpos_reach_none : ∀ c ∈ PosComps, ∀ v ∈ compVerts J_opt c,
        (edgeGraph J_aux).Reachable none (some v) := by
      intro c hc v hv
      let w := (hpick_pos c hc).choose
      have hw_comp : w ∈ compVerts J_opt c := (hpick_pos c hc).choose_spec.1
      have hnw_mem : s((none : Option V), some w) ∈ J_aux :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)
      have hnw_adj : (edgeGraph J_aux).Adj none (some w) :=
        edgeGraph_adj_iff.mpr ⟨hnw_mem, by simp⟩
      have hwv : (edgeGraph J_opt).Reachable w v :=
        SimpleGraph.ConnectedComponent.exact
          ((mem_compVerts_iff.mp hw_comp).trans (mem_compVerts_iff.mp hv).symm)
      exact hnw_adj.reachable.trans (hlift_reach w v hwv)
    let B : Finset (edgeGraph J_opt).ConnectedComponent :=
      Finset.univ.filter (fun c => ∃ v ∈ compVerts J_opt c, some v ∈ A)
    have hA_some : ∀ v : V, some v ∈ A ↔ (edgeGraph J_opt).connectedComponentMk v ∈ B := by
      intro v
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; exact ⟨v, mem_compVerts_iff.mpr rfl, hv⟩
      · rintro ⟨w, hw, hwA⟩
        have hreach : (edgeGraph J_opt).Reachable w v :=
          SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw)
        exact (mem_iff_of_reachable_of_not_covers hnotcov (hlift_reach w v hreach)).mp hwA
    have hA_charge : ∑ x ∈ A, I_aux.charge x =
        (if (none : Option V) ∈ A then -I.totalCharge else 0) +
          ∑ c ∈ B, ∑ v ∈ compVerts J_opt c, I.charge v := by
      have h1 : ∑ x ∈ A, I_aux.charge x =
          (if (none : Option V) ∈ A then I_aux.charge none else 0) +
            ∑ v ∈ uncontract J_opt B, I.charge v := by
        have hpart : A = (if (none : Option V) ∈ A then {none} else ∅) ∪
            (uncontract J_opt B).image some := by
          ext x
          cases x with
          | none =>
            by_cases hn : (none : Option V) ∈ A <;> simp [hn]
          | some v =>
            by_cases hn : (none : Option V) ∈ A <;> simp [hn, mem_uncontract_iff, hA_some]
        conv_lhs => rw [hpart]
        rw [Finset.sum_union]
        · congr 1
          · split_ifs <;> simp
          · rw [Finset.sum_image (fun _ _ _ _ h => Option.some_injective V h)]
            rfl
        · rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
          split_ifs at hx₁ <;> simp at hx₁
      rw [h1, sum_uncontract_charge]; rfl
    have hpos_iff : ∀ c ∈ PosComps, c ∈ B ↔ (none : Option V) ∈ A := by
      intro c hc
      obtain ⟨v, hv, _⟩ := hpick_pos c hc
      have hr := hpos_reach_none c hc v hv
      have hiff := mem_iff_of_reachable_of_not_covers hnotcov hr
      rw [hiff, hA_some, mem_compVerts_iff.mp hv]
    have hnonpos_zero : ∀ c : (edgeGraph J_opt).ConnectedComponent,
        c ∉ PosComps → ∑ v ∈ compVerts J_opt c, I.charge v = 0 := by
      intro c hc
      have hge := hopt_comp c
      have hle : ¬ (0 < ∑ v ∈ compVerts J_opt c, I.charge v) := fun h =>
        hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hsum_pos_tot : ∑ c ∈ PosComps, ∑ v ∈ compVerts J_opt c, I.charge v = I.totalCharge := by
      rw [← hsum_all, ← Finset.sum_subset (Finset.subset_univ PosComps)]
      intro c _ hnc; exact hnonpos_zero c hnc
    by_cases hnoneA : (none : Option V) ∈ A
    · have hPosSubB : PosComps ⊆ B := fun c hc => (hpos_iff c hc).mpr hnoneA
      have hsumB : ∑ c ∈ B, ∑ v ∈ compVerts J_opt c, I.charge v = I.totalCharge := by
        rw [← hsum_pos_tot, ← Finset.sum_subset hPosSubB]
        intro c _ hnc; exact hnonpos_zero c hnc
      simp only [hnoneA, ↓reduceIte] at hA_charge
      rw [hA_charge, hsumB] at hA
      omega
    · have hB_eq0 : ∑ c ∈ B, ∑ v ∈ compVerts J_opt c, I.charge v = 0 := by
        refine Finset.sum_eq_zero fun c hc => hnonpos_zero c fun hpc =>
          hnoneA ((hpos_iff c hpc).mp hc)
      simp only [hnoneA, ↓reduceIte] at hA_charge
      rw [hA_charge, hB_eq0] at hA
      omega
  -- 3. Apply our unconditional `(2, +2)` degree-bounded proper cover theorem
  have ⟨hprop, hemp_aux⟩ := gp2p_zeroFamily_isProper I_aux (gp2p_auxZero_totalCharge I)
  obtain ⟨J'_aux, hJ'_feas, hJ'_deg, hJ'_cost⟩ :=
    exists_degreeBounded_proper_cover hc_aux_nn hprop hemp_aux none p_star
      ⟨J_aux, isFeasibleCover_iff.mpr ⟨hJ_aux_G, hJ_aux_cov⟩, hJ_aux_deg.le⟩
  obtain ⟨hJ'_G, hJ'_cov⟩ := isFeasibleCover_iff.mp hJ'_feas
  -- 4. Remove edges incident to `none` to obtain `J' ⊆ E(I.graph)`
  let J' : Finset (Sym2 V) :=
    I.graph.edgeFinset.filter (fun e => Sym2.map some e ∈ J'_aux)
  have hJ'_sub_G : ∀ e ∈ J', e ∈ I.graph.edgeSet := fun e he =>
    SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  have hJ'_cost_le : edgeSetCost I.cost J' ≤ 2 * edgeSetCost I.cost J_opt := by
    have h1 : edgeSetCost I.cost J' ≤ edgeSetCost I_aux.cost J'_aux := by
      rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
      calc ∑ e ∈ J', I.cost e
          = ∑ e ∈ J'.image (Sym2.map some), I_aux.cost e := by
            rw [Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective (Option.some_injective V) h)]
            refine Finset.sum_congr rfl fun e _ => ?_
            induction e using Sym2.ind with
            | _ u v => rfl
        _ ≤ ∑ e ∈ J'_aux, I_aux.cost e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hc_aux_nn e)
            intro e he
            obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
            exact (Finset.mem_filter.mp he₀).2
    have h2 := hJ'_cost J_aux (isFeasibleCover_iff.mpr ⟨hJ_aux_G, hJ_aux_cov⟩) hJ_aux_deg.le
    rw [hJ_aux_cost] at h2
    linarith
  -- 5. Count negative components of `(V, J')`: at most `deg_{J'_aux}(none) - 1 ≤ p_star + 1`
  let _ : Fintype (edgeGraph J').ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J'))
  let NegComps : Finset (edgeGraph J').ConnectedComponent :=
    Finset.univ.filter (fun c => ∑ v ∈ compVerts J' c, I.charge v < 0)
  have hNeg_hit_none : ∀ c ∈ NegComps, ∃ v ∈ compVerts J' c,
      s((none : Option V), some v) ∈ J'_aux := by
    intro c hc
    by_contra hno; push Not at hno
    let A_c : Finset (Option V) := (compVerts J' c).image some
    have hAc_zero : A_c ∈ I_aux.zeroFamily := by
      rw [GP2PInstance.mem_zeroFamily_iff, Finset.sum_image
        (fun _ _ _ _ h => Option.some_injective V h)]
      have hneg := (Finset.mem_filter.mp hc).2
      change ∑ v ∈ compVerts J' c, I.charge v ≠ 0
      omega
    obtain ⟨e, heJ', hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hJ'_cov) A_c hAc_zero)
    obtain ⟨x, y, rfl, hx, hy⟩ := edgeCoversSet_iff.mp hecov
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hx
    cases y with
    | none => exact hno u huC (by rwa [Sym2.eq_swap])
    | some w =>
      have huw_G : I.graph.Adj u w := hJ'_G s(some u, some w) heJ'
      have huw_J' : s(u, w) ∈ J' :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huw_G, heJ'⟩
      have hadj : (edgeGraph J').Adj u w := edgeGraph_adj_iff.mpr ⟨huw_J', huw_G.ne⟩
      have hwC : w ∈ compVerts J' c :=
        mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans
            (mem_compVerts_iff.mp huC))
      exact hy (Finset.mem_image_of_mem _ hwC)
  have hPos_hit_none : ∃ c : (edgeGraph J').ConnectedComponent,
      c ∉ NegComps ∧ ∃ v ∈ compVerts J' c, s((none : Option V), some v) ∈ J'_aux := by
    let K_none : Finset (Option V) :=
      compVerts J'_aux ((edgeGraph J'_aux).connectedComponentMk none)
    have hK_zero : ∑ x ∈ K_none, I_aux.charge x = 0 := by
      by_contra hne
      have hmem : K_none ∈ I_aux.zeroFamily := (GP2PInstance.mem_zeroFamily_iff I_aux).mpr hne
      obtain ⟨e, heJ', hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hJ'_cov) K_none hmem)
      obtain ⟨x, y, rfl, hx, hy⟩ := edgeCoversSet_iff.mp hecov
      have hne_xy : x ≠ y := fun h => hy (h ▸ hx)
      have hadj : (edgeGraph J'_aux).Adj x y := edgeGraph_adj_iff.mpr ⟨heJ', hne_xy⟩
      have hEq := SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      exact hy (mem_compVerts_iff.mpr (hEq.symm.trans (mem_compVerts_iff.mp hx)))
    let K_comps : Finset (edgeGraph J').ConnectedComponent :=
      Finset.univ.filter (fun c => ∃ v ∈ compVerts J' c, some v ∈ K_none)
    have hlift_J' : ∀ {x y : V}, (edgeGraph J').Reachable x y →
        (edgeGraph J'_aux).Reachable (some x) (some y) := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b d hab _ ih =>
        have hmem : s(some a, some b) ∈ J'_aux :=
          (Finset.mem_filter.mp (edgeGraph_adj_iff.mp hab).1).2
        have hadj : (edgeGraph J'_aux).Adj (some a) (some b) :=
          edgeGraph_adj_iff.mpr ⟨hmem, fun h => hab.ne (Option.some_injective V h)⟩
        exact hadj.reachable.trans ih
    have hK_some : ∀ v : V, some v ∈ K_none ↔ (edgeGraph J').connectedComponentMk v ∈ K_comps := by
      intro v
      simp only [K_comps, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; exact ⟨v, mem_compVerts_iff.mpr rfl, hv⟩
      · rintro ⟨w, hw, hwK⟩
        have hreach : (edgeGraph J').Reachable w v :=
          SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw)
        exact mem_compVerts_iff.mpr
          ((SimpleGraph.ConnectedComponent.eq.mpr (hlift_J' hreach)).symm.trans
            (mem_compVerts_iff.mp hwK))
    have hK_sum : ∑ c ∈ K_comps, ∑ v ∈ compVerts J' c, I.charge v = I.totalCharge := by
      have hpart : K_none = insert (none : Option V) ((uncontract J' K_comps).image some) := by
        ext x
        cases x with
        | none => simp [K_none, mem_compVerts_iff]
        | some v => simp [mem_uncontract_iff, hK_some]
      have hnot : (none : Option V) ∉ (uncontract J' K_comps).image some := by simp
      rw [hpart, Finset.sum_insert hnot, Finset.sum_image
        (fun _ _ _ _ h => Option.some_injective V h)] at hK_zero
      change -I.totalCharge + ∑ v ∈ uncontract J' K_comps, I.charge v = 0 at hK_zero
      rw [sum_uncontract_charge] at hK_zero
      omega
    have hK_direct : ∀ c ∈ K_comps, ∃ v ∈ compVerts J' c,
        s((none : Option V), some v) ∈ J'_aux := by
      intro c hc
      obtain ⟨w, hwC, hwK⟩ := (Finset.mem_filter.mp hc).2
      have hreach : (edgeGraph J'_aux).Reachable none (some w) :=
        (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hwK)).symm
      obtain ⟨p⟩ := hreach
      have hex_rev : ∀ {x y : Option V} (q : (edgeGraph J'_aux).Walk x y) (u : V),
          x = some u → y = none →
          ∃ v : V, (edgeGraph J').Reachable u v ∧ s((none : Option V), some v) ∈ J'_aux := by
        intro x y q
        induction q with
        | nil => intro u hx hy; rw [hx] at hy; simp at hy
        | @cons a b d hab _ ih =>
          intro u ha hd
          subst ha; subst hd
          cases b with
          | none =>
            exact ⟨u, SimpleGraph.Reachable.refl u,
              by rw [Sym2.eq_swap]; exact (edgeGraph_adj_iff.mp hab).1⟩
          | some b_v =>
            have hmem_J' : s(u, b_v) ∈ J' :=
              Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
                (hJ'_G s(some u, some b_v) (edgeGraph_adj_iff.mp hab).1),
                (edgeGraph_adj_iff.mp hab).1⟩
            have hadj_J' : (edgeGraph J').Adj u b_v :=
              edgeGraph_adj_iff.mpr ⟨hmem_J', fun h => hab.ne (by rw [h])⟩
            obtain ⟨v, hbv, hnv⟩ := ih b_v rfl rfl
            exact ⟨v, hadj_J'.reachable.trans hbv, hnv⟩
      obtain ⟨v, hwv, hnv⟩ := hex_rev p.reverse w rfl rfl
      exact ⟨v, mem_compVerts_iff.mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hwv).symm.trans (mem_compVerts_iff.mp hwC)), hnv⟩
    have hex_nonneg : ∃ c ∈ K_comps, c ∉ NegComps := by
      by_contra hall; push Not at hall
      have hle0 : ∑ c ∈ K_comps, ∑ v ∈ compVerts J' c, I.charge v ≤ 0 :=
        Finset.sum_nonpos fun c hc => le_of_lt (Finset.mem_filter.mp (hall c hc)).2
      omega
    obtain ⟨c₀, hc₀K, hc₀_notneg⟩ := hex_nonneg
    exact ⟨c₀, hc₀_notneg, hK_direct c₀ hc₀K⟩
  obtain ⟨c₀, hc₀_notneg, v₀, hv₀C, hv₀_edge⟩ := hPos_hit_none
  have hNeg_le : NegComps.card + 1 ≤ p_star + 2 := by
    let S_comps : Finset (edgeGraph J').ConnectedComponent := insert c₀ NegComps
    have hhit_all : ∀ c ∈ S_comps, ∃ v ∈ compVerts J' c,
        s((none : Option V), some v) ∈ J'_aux := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hneg
      · exact ⟨v₀, hv₀C, hv₀_edge⟩
      · exact hNeg_hit_none c hneg
    let f : S_comps → (J'_aux.filter (fun e => (none : Option V) ∈ e)) := fun c =>
      ⟨s((none : Option V), some (hhit_all c.1 c.2).choose),
        Finset.mem_filter.mpr ⟨(hhit_all c.1 c.2).choose_spec.2, Sym2.mem_mk_left _ _⟩⟩
    have hfinj : Function.Injective f := by
      intro c₁ c₂ hEq
      have hval := congrArg Subtype.val hEq
      simp only [f, Sym2.eq_iff] at hval
      have hvEq : (hhit_all c₁.1 c₁.2).choose = (hhit_all c₂.1 c₂.2).choose := by
        rcases hval with ⟨_, h⟩ | ⟨h, _⟩
        · exact Option.some_injective V h
        · simp at h
      have h1 := mem_compVerts_iff.mp (hhit_all c₁.1 c₁.2).choose_spec.1
      have h2 := mem_compVerts_iff.mp (hvEq ▸ (hhit_all c₂.1 c₂.2).choose_spec.1)
      exact Subtype.ext (h1.symm.trans h2)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_coe] at hcard
    rw [Finset.card_insert_of_notMem hc₀_notneg, ← edgeDeg_eq_card] at hcard
    omega
  -- 6. Solve the residual G-P2P instance `I.contract J'` using Lemma `l:P2P`
  have hres_feas : (I.contract J').IsFeasible (projectEdgeSet J' J_opt) := by
    rw [gp2p_isFeasible_iff_isFeasibleCover, ← gp2p_residualFamily_eq]
    exact isFeasibleCover_iff.mpr
      ⟨projectEdgeSet_subset_edgeSet hopt_G, coversFamily_projectEdgeSet
        ((gp2p_isFeasible_iff_isFeasibleCover I).mp hopt_feas).coversFamily⟩
  obtain ⟨J''_c, hJ''_feas, hJ''_cost⟩ :=
    lemma_P2P_approx hα qtAlg hqt (I.contract J') (contractCost_nonneg hc J')
      ⟨projectEdgeSet J' J_opt, hres_feas⟩
  have hJ''_G : ∀ e' ∈ J''_c, e' ∈ (contractGraph I.graph J').edgeSet :=
    ((GP2PInstance.isFeasible_iff _).mp hJ''_feas).1
  let J'' : Finset (Sym2 V) := liftEdgeSet I.graph I.cost J' J''_c
  let J_out : Finset (Sym2 V) := J' ∪ J''
  have ⟨hdc, hemp⟩ := gp2p_isDisjointnessCompliable I
  have hOut_feas : I.IsFeasible J_out := by
    rw [gp2p_isFeasible_iff_isFeasibleCover, isFeasibleCover_iff]
    refine ⟨fun e he => ?_, ?_⟩
    · rcases Finset.mem_union.mp he with h1 | h2
      · exact hJ'_sub_G e h1
      · exact liftEdgeSet_subset_edgeSet hJ''_G e h2
    · rw [← numCores_eq_zero_iff_coversFamily hdc hemp J_out,
        numCores_union_liftEdgeSet hdc hemp hJ''_G]
      have hcov_res : CoversFamily (residualFamily I.family J') J''_c := by
        rw [gp2p_residualFamily_eq]
        exact ((gp2p_isFeasible_iff_isFeasibleCover (I.contract J')).mp hJ''_feas).coversFamily
      have hres_dc := residualFamily_isDisjointnessCompliable hdc J'
      have hres_emp :
          (∅ : Finset (edgeGraph J').ConnectedComponent) ∉ residualFamily I.family J' := by
        rw [gp2p_residualFamily_eq]; exact (gp2p_isDisjointnessCompliable _).2
      exact (numCores_eq_zero_iff_coversFamily hres_dc hres_emp J''_c).mpr hcov_res
  refine ⟨J_out, hOut_feas, ?_⟩
  have hJ''_cost_le : edgeSetCost I.cost J'' ≤
      (α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ)) * edgeSetCost I.cost J_opt := by
    have h1 := hJ''_cost (projectEdgeSet J' J_opt) hres_feas
    have h2 : edgeSetCost I.cost J'' = edgeSetCost (contractCost I.graph I.cost J') J''_c :=
      edgeSetCost_liftEdgeSet_eq hJ''_G
    have h3 : edgeSetCost (contractCost I.graph I.cost J') (projectEdgeSet J' J_opt) ≤
        edgeSetCost I.cost J_opt := edgeSetCost_projectEdgeSet_le hc hopt_G
    have hneg_card : (Finset.univ.filter (fun c : (edgeGraph J').ConnectedComponent =>
        (I.contract J').charge c < 0)).card = NegComps.card := rfl
    rw [hneg_card] at h1
    have hlog_le : Real.log (NegComps.card : ℝ) ≤ Real.log ((p_star + 2 : ℕ) : ℝ) := by
      by_cases h0 : NegComps.card = 0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p_star + 2))
      · exact Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (Nat.cast_le.mpr (by omega))
    have hρ_nn : 0 ≤ max α 2 := le_trans (by norm_num) (le_max_right α 2)
    have hfac_le : α + max α 2 * Real.log (NegComps.card : ℝ) ≤
        α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hρ_nn)
    have hfac_nn : 0 ≤ α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ) := by
      have : 0 ≤ Real.log ((p_star + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p_star + 2))
      nlinarith
    calc edgeSetCost I.cost J''
        = edgeSetCost (contractCost I.graph I.cost J') J''_c := h2
      _ ≤ (α + max α 2 * Real.log (NegComps.card : ℝ)) *
            edgeSetCost (contractCost I.graph I.cost J') (projectEdgeSet J' J_opt) := h1
      _ ≤ (α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ)) *
            edgeSetCost (contractCost I.graph I.cost J') (projectEdgeSet J' J_opt) := by
          have hproj_nn : 0 ≤ edgeSetCost (contractCost I.graph I.cost J')
              (projectEdgeSet J' J_opt) := by
            rw [edgeSetCost_eq_sum]
            exact Finset.sum_nonneg fun e _ => contractCost_nonneg hc J' e
          exact mul_le_mul_of_nonneg_right hfac_le hproj_nn
      _ ≤ (α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ)) * edgeSetCost I.cost J_opt :=
          mul_le_mul_of_nonneg_left h3 hfac_nn
  have hunion := edgeSetCost_union_le hc J' J''
  change edgeSetCost I.cost (J' ∪ J'') ≤
    (2 + (α + max α 2 * Real.log ((p_star + 2 : ℕ) : ℝ))) * edgeSetCost I.cost J_opt
  linarith

/-- **Theorem `t:P2P`** (`main.tex:334-339`, `782`): specializing `α = 3` (from the `3`-approx
for Quota Tree `[Garg3, JMP]`):
1. G-P2P admits approximation ratio `3 * (Real.log τ + 1)`, where `τ = |{v : b(v) < 0}|`.
2. For `b(V) > 0`, G-P2P also admits approximation ratio `2 + 3 * (Real.log (b(V) + 2) + 1)`. -/
theorem theorem_P2P_approx [Fintype V]
    (qtAlg3 : ∀ {W : Type u} [Fintype W] [DecidableEq W], QuotaTreeInstance W → Finset (Sym2 W))
    (hqt3 : ∀ {W : Type u} [Fintype W] [DecidableEq W] (Q : QuotaTreeInstance W),
      (∀ e, 0 ≤ Q.cost e) → (∃ R, Q.IsFeasible R) →
        Q.IsFeasible (qtAlg3 Q) ∧
        ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (qtAlg3 Q) ≤ 3 * edgeSetCost Q.cost R)
    (I : GP2PInstance V) (hc : ∀ e, 0 ≤ I.cost e)
    (hfeas : ∃ J : Finset (Sym2 V), I.IsFeasible J) :
    (∃ J₁ : Finset (Sym2 V), I.IsFeasible J₁ ∧
      ∀ J_opt : Finset (Sym2 V), I.IsFeasible J_opt →
        edgeSetCost I.cost J₁ ≤
          3 * (Real.log ((Finset.univ.filter (fun v => I.charge v < 0)).card : ℝ) + 1) *
            edgeSetCost I.cost J_opt) ∧
    (0 < I.totalCharge →
      ∀ J_opt : Finset (Sym2 V), I.IsFeasible J_opt →
        ∃ J₂ : Finset (Sym2 V), I.IsFeasible J₂ ∧
          edgeSetCost I.cost J₂ ≤
            (2 + 3 * (Real.log ((I.totalCharge.toNat + 2 : ℕ) : ℝ) + 1)) *
              edgeSetCost I.cost J_opt) := by
  have hmax3 : max (3 : ℝ) 2 = 3 := max_eq_left (by norm_num)
  constructor
  · obtain ⟨J₁, hJ₁_feas, hJ₁_le⟩ := lemma_P2P_approx (by norm_num : (1 : ℝ) ≤ 3) qtAlg3 hqt3
      I hc hfeas
    refine ⟨J₁, hJ₁_feas, fun J_opt hJ_opt => ?_⟩
    have h1 := hJ₁_le J_opt hJ_opt
    rw [hmax3] at h1
    linarith
  · intro hpos J_opt hJ_opt
    obtain ⟨hp_le, J₂, hJ₂_feas, hJ₂_le⟩ :=
      lemma_GP2P_approx (by norm_num : (1 : ℝ) ≤ 3) qtAlg3 hqt3 I hc hpos hJ_opt
    refine ⟨J₂, hJ₂_feas, ?_⟩
    rw [hmax3] at hJ₂_le
    have hlog_le : Real.log (({c : (edgeGraph J_opt).ConnectedComponent |
          0 < ∑ v ∈ compVerts J_opt c, I.charge v}.ncard + 2 : ℕ) : ℝ) ≤
        Real.log ((I.totalCharge.toNat + 2 : ℕ) : ℝ) := by
      refine Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr ?_)
      exact Nat.add_le_add_right hp_le 2
    have hopt_nn : 0 ≤ edgeSetCost I.cost J_opt := by
      rw [edgeSetCost_eq_sum]; exact Finset.sum_nonneg fun e _ => hc e
    nlinarith

end GP2PApplications

end

end Papers.arxiv_2512_20180
