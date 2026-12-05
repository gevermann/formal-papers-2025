module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedRelativeHomology
public import Papers.arxiv_2510_23255.Connectedness

/-!
# Recursive Nerve Structure, Path-Connectedness, $H_1$ Surjectivity, and Exact Sequences

Section 5 and Main Results E & F of `arXiv:2510.23255v2`: inductive component bijectivity from
connected
single-step nerves (`lem:induction`), counterexample to its converse on `twoGeneratorIFS`,
connectedness and component path-connectedness (`cor:SuffConn`, `cor:CompIsPathCon`,
`res:PathConn`), surjectivity of $\phi_* : H_1(\mathcal{N}_{0,k+1}) \to H_1(\mathcal{N}_{0,k})$
(`lem:H1surj`), direct-sum homology of $\mathcal{M}_{j,k,\ell}$ (`lem:homologyOfMjkl`), and the
long exact homology sequence of $(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$ (`th:exact`,
`res:exact`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23255.NonautonomousIFS.nerveComponentsProj_bijective_of_isConnectedComplex`:
  Lemma 5.3 (`lem:induction`).
- `Papers.arxiv_2510_23255.twoGeneratorIFS_converse_counterexample_lemma_induction`:
  counterexample to the converse of Lemma 5.3 (`L1349–1352`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.isConnected_limitSet_of_forall_nerve_succ`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.locallyConnected_and_components_pathConnected`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.pathConnected_of_step_overlapChains`:
  Corollaries 5.4–5.5 and Main Result E (`cor:SuffConn`, `cor:CompIsPathCon`, `res:PathConn`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.nerveProj_orientedHomology_one_surjective`:
  Lemma 5.6 (`lem:H1surj`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.subcomplexMjklHomologyEquiv`:
  Lemma 5.8 (`lem:homologyOfMjkl`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.subcomplexPair_exact_inclusion_quotient`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.subcomplexPair_exact_quotient_connecting`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.subcomplexPair_exact_connecting_inclusion`:
  Theorem 5.9 and Main Result F (`th:exact`, `res:exact`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{res:PathConn}` (`L323–331`), `\label{res:exact}` (`L349–365`).
  - `\label{def:xi}` (`L1306–1311`), `\label{lem:xiSimplicial}` (`L1313–1322`),
    `\label{lem:induction}` (`L1324–1347`), converse counterexample (`L1349–1352`),
    `\label{cor:SuffConn}` (`L1354–1365`), `\label{cor:CompIsPathCon}` (`L1367–1377`),
    `\label{lem:H1surj}` (`L1382–1412`), `\label{def:subcomplex}` (`L1417–1420`),
    `\label{lem:homologyOfMjkl}` (`L1422–1431`), `\label{th:exact}` (`L1437–1451`).
-/

public section

noncomputable section

open scoped DirectSum NNReal

namespace Papers.arxiv_2510_23255

open Filter Topology PreAbstractSimplicialComplex

universe u v w

/-! ### 1. Inductive component bijectivity (`lem:induction`) and counterexample (`L1349–1352`) -/

section InductiveBijectivity

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]

omit [∀ (r : ℕ), DecidableEq (I r)] in
private lemma nerveComponentOf_eq_of_phiVertex_eq {j k : ℕ} (hjk : j ≤ k)
    (hconn : (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex)
    {w₁ w₂ : StageWord I j (k + 1)} (hphi : phiVertex hjk w₁ = phiVertex hjk w₂) :
    Φ.nerveComponentOf j (k + 1) w₁ = Φ.nerveComponentOf j (k + 1) w₂ := by
  classical
  let u := phiVertex hjk w₁
  let s₁ := stageWordSingle k (lastCoord hjk w₁)
  let s₂ := stageWordSingle k (lastCoord hjk w₂)
  have hw₁ : Φ.xiSimplicialMap hjk (Nat.le_succ k) u s₁ = w₁ := by
    rw [Φ.xiSimplicialMap_apply, ← stageWordSnoc_def, stageWordSnoc_phiVertex_lastCoord]
  have hw₂ : Φ.xiSimplicialMap hjk (Nat.le_succ k) u s₂ = w₂ := by
    rw [Φ.xiSimplicialMap_apply, ← stageWordSnoc_def]
    dsimp only [u]; rw [hphi, stageWordSnoc_phiVertex_lastCoord]
  have hsub : Subsingleton (Φ.NerveComponents k (k + 1)) :=
    (isConnectedComplex_iff _).mp hconn |>.2
  have hc_eq : Φ.nerveComponentOf k (k + 1) s₁ = Φ.nerveComponentOf k (k + 1) s₂ :=
    @Subsingleton.elim _ hsub _ _
  have hmap := congrArg (Φ.xiSimplicialMap hjk (Nat.le_succ k) u).componentsMap hc_eq
  rw [Φ.nerveComponentOf_def, Φ.nerveComponentOf_def, SimplicialMap.componentsMap_mk,
    SimplicialMap.componentsMap_mk, Φ.nerveVertex_def, Φ.nerveVertex_def] at hmap
  rw [Φ.nerveComponentOf_def, Φ.nerveComponentOf_def, Φ.nerveVertex_def, Φ.nerveVertex_def]
  have heq₁ : (⟨(Φ.xiSimplicialMap hjk (Nat.le_succ k) u) s₁,
      (Φ.xiSimplicialMap hjk (Nat.le_succ k) u).map_mem_vertices
        ((Φ.nerveComplex k (k + 1)).singleton_mem s₁)⟩ :
      (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.vertices) =
      ⟨w₁, (Φ.nerveComplex j (k + 1)).singleton_mem w₁⟩ := Subtype.ext hw₁
  have heq₂ : (⟨(Φ.xiSimplicialMap hjk (Nat.le_succ k) u) s₂,
      (Φ.xiSimplicialMap hjk (Nat.le_succ k) u).map_mem_vertices
        ((Φ.nerveComplex k (k + 1)).singleton_mem s₂)⟩ :
      (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.vertices) =
      ⟨w₂, (Φ.nerveComplex j (k + 1)).singleton_mem w₂⟩ := Subtype.ext hw₂
  rwa [heq₁, heq₂] at hmap

/-- **Lemma 5.3 (`lem:induction`)**: for any $j \le k$ (in particular $j = 0, k > 0$), if
$\mathcal{N}_{k, k+1}$ is connected, then
$\phi_* : \mathrm{Con}(\mathcal{N}_{j, k+1}) \to \mathrm{Con}(\mathcal{N}_{j, k})$ is bijective. -/
theorem NonautonomousIFS.nerveComponentsProj_bijective_of_isConnectedComplex
    {j k : ℕ} (hjk : j ≤ k)
    (hconn : (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    Function.Bijective (Φ.nerveComponentsProj hjk) := by
  refine ⟨fun c₁ c₂ hproj ↦ ?_, Φ.nerveComponentsProj_surjective hjk⟩
  rcases Quot.exists_rep c₁ with ⟨u₀, rfl⟩
  rcases Quot.exists_rep c₂ with ⟨v₀, rfl⟩
  rw [Φ.quot_mk_eq_nerveComponentOf, Φ.quot_mk_eq_nerveComponentOf,
    Φ.nerveComponentsProj_of, Φ.nerveComponentsProj_of] at hproj
  rw [Φ.quot_mk_eq_nerveComponentOf, Φ.quot_mk_eq_nerveComponentOf]
  rw [Φ.nerveComponentOf_def, Φ.nerveComponentOf_def] at hproj
  have hrel : (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.EdgePathRel
      (Φ.nerveVertex j k (phiVertex hjk u₀.1)) (Φ.nerveVertex j k (phiVertex hjk v₀.1)) :=
    simplicialComponents_mk_eq_iff.mp hproj
  suffices hstep : ∀ q : (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.vertices,
      (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.EdgePathRel
        (Φ.nerveVertex j k (phiVertex hjk u₀.1)) q →
      ∀ w : StageWord I j (k + 1), phiVertex hjk w = q.1 →
        Φ.nerveComponentOf j (k + 1) u₀.1 = Φ.nerveComponentOf j (k + 1) w from
    hstep (Φ.nerveVertex j k (phiVertex hjk v₀.1)) hrel v₀.1 (by rw [Φ.nerveVertex_def])
  intro q hpath
  rw [edgePathRel_def] at hpath
  induction hpath with
  | refl =>
    intro w hw
    rw [Φ.nerveVertex_def] at hw
    exact nerveComponentOf_eq_of_phiVertex_eq Φ hjk hconn hw.symm
  | @tail a b _ hab ih =>
    intro w hw
    obtain ⟨σ', hσ'_mem, -, hσ'_img⟩ := Φ.nerveProj_surjective_simplices hjk hab
    have ha_img : a.1 ∈ σ'.image (Φ.nerveProj hjk) := by
      rw [hσ'_img]; exact Finset.mem_insert_self _ _
    have hb_img : b.1 ∈ σ'.image (Φ.nerveProj hjk) := by
      rw [hσ'_img]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_image.mp ha_img with ⟨a', ha'σ, ha'_eq⟩
    rcases Finset.mem_image.mp hb_img with ⟨b', hb'σ, hb'_eq⟩
    rw [Φ.nerveProj_apply] at ha'_eq hb'_eq
    have h_ua' : Φ.nerveComponentOf j (k + 1) u₀.1 = Φ.nerveComponentOf j (k + 1) a' :=
      ih a' ha'_eq
    have h_a'b' : Φ.nerveComponentOf j (k + 1) a' = Φ.nerveComponentOf j (k + 1) b' := by
      rw [Φ.nerveComponentOf_def, Φ.nerveComponentOf_def]
      exact component_eq_of_mem_face hσ'_mem
        (by rw [Φ.nerveVertex_def]; exact ha'σ) (by rw [Φ.nerveVertex_def]; exact hb'σ)
    have h_b'w : Φ.nerveComponentOf j (k + 1) b' = Φ.nerveComponentOf j (k + 1) w :=
      nerveComponentOf_eq_of_phiVertex_eq Φ hjk hconn (hb'_eq.trans hw.symm)
    exact h_ua'.trans (h_a'b'.trans h_b'w)

end InductiveBijectivity

section ConverseCounterexample

/-- **Counterexample to the converse of Lemma 5.3 (`arXivVer2.tex`, `L1349–1352`)**: in
`twoGeneratorIFS` (`ex:twoGenerator`), both $\mathcal{N}_{0,1}$ and $\mathcal{N}_{0,2}$ are
connected (so $\phi_* : \mathrm{Con}(\mathcal{N}_{0,2}) \to \mathrm{Con}(\mathcal{N}_{0,1})$ is
bijective), whereas $\mathcal{N}_{1,2}$ is disconnected. -/
theorem twoGeneratorIFS_converse_counterexample_lemma_induction :
    (twoGeneratorIFS.nerveComplex 0 1).toPreAbstractSimplicialComplex.IsConnectedComplex ∧
      (twoGeneratorIFS.nerveComplex 0 2).toPreAbstractSimplicialComplex.IsConnectedComplex ∧
      Function.Bijective (twoGeneratorIFS.nerveComponentsProj (Nat.zero_le 1)) ∧
      ¬ (twoGeneratorIFS.nerveComplex 1 2).toPreAbstractSimplicialComplex.IsConnectedComplex := by
  have h01 : (twoGeneratorIFS.nerveComplex 0 1).toPreAbstractSimplicialComplex
      |>.IsConnectedComplex := by
    rw [isConnectedComplex_iff_isConnected]
    refine ⟨⟨twoGenVertex1 0 false, (twoGeneratorIFS.nerveComplex 0 1).singleton_mem _⟩,
      fun u _ v _ ↦ ?_⟩
    have hedge : ({twoGenVertex1 0 false, twoGenVertex1 0 true} : Finset _) ∈
        twoGeneratorIFS.nerveComplex 0 1 := by
      change _ ∈ (twoGeneratorIFS.nerveComplex 0 1).faces
      rw [faces_twoGeneratorIFS_nerveComplex_zero_one]; simp
    have hu : u = twoGenVertex1 0 false ∨ u = twoGenVertex1 0 true := by
      have hsing : ({u} : Finset _) ∈ (twoGeneratorIFS.nerveComplex 0 1).faces :=
        (twoGeneratorIFS.nerveComplex 0 1).singleton_mem u
      rw [faces_twoGeneratorIFS_nerveComplex_zero_one] at hsing
      rcases hsing with h | h | h
      · exact Or.inl (Finset.singleton_injective h)
      · exact Or.inr (Finset.singleton_injective h)
      · have hmem : u ∈ ({twoGenVertex1 0 false, twoGenVertex1 0 true} : Finset _) := by
          rw [← h]; exact Finset.mem_singleton_self u
        simpa using hmem
    have hv : v = twoGenVertex1 0 false ∨ v = twoGenVertex1 0 true := by
      have hsing : ({v} : Finset _) ∈ (twoGeneratorIFS.nerveComplex 0 1).faces :=
        (twoGeneratorIFS.nerveComplex 0 1).singleton_mem v
      rw [faces_twoGeneratorIFS_nerveComplex_zero_one] at hsing
      rcases hsing with h | h | h
      · exact Or.inl (Finset.singleton_injective h)
      · exact Or.inr (Finset.singleton_injective h)
      · have hmem : v ∈ ({twoGenVertex1 0 false, twoGenVertex1 0 true} : Finset _) := by
          rw [← h]; exact Finset.mem_singleton_self v
        simpa using hmem
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hedge
    · exact Relation.ReflTransGen.single (by
        change ({twoGenVertex1 0 true, twoGenVertex1 0 false} : Finset _) ∈
          twoGeneratorIFS.nerveComplex 0 1
        rwa [Finset.pair_comm])
    · exact Relation.ReflTransGen.refl
  have h02 : (twoGeneratorIFS.nerveComplex 0 2).toPreAbstractSimplicialComplex
      |>.IsConnectedComplex := by
    have hJ : IsConnected twoGeneratorIFS.limitSet := by
      rw [twoGeneratorIFS_limitSet_eq_univ]
      have _ : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
        isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
      exact isConnected_univ
    exact (twoGeneratorIFS.isConnected_limitSet_iff_nerveComplex.mp hJ) 1
  have hbij : Function.Bijective (twoGeneratorIFS.nerveComponentsProj (Nat.zero_le 1)) := by
    have _ : Subsingleton (twoGeneratorIFS.NerveComponents 0 2) :=
      (isConnectedComplex_iff _).mp h02 |>.2
    have _ : Subsingleton (twoGeneratorIFS.NerveComponents 0 1) :=
      (isConnectedComplex_iff _).mp h01 |>.2
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      twoGeneratorIFS.nerveComponentsProj_surjective (Nat.zero_le 1)⟩
  have hnot12 : ¬ IsConnectedComplex
      (twoGeneratorIFS.nerveComplex 1 2).toPreAbstractSimplicialComplex := by
    rw [isConnectedComplex_iff_isConnected]
    intro hc
    have hrel := hc.2 (twoGenVertex1 1 false)
      ((twoGeneratorIFS.nerveComplex 1 2).singleton_mem _)
      (twoGenVertex1 1 true)
      ((twoGeneratorIFS.nerveComplex 1 2).singleton_mem _)
    have heq_vert : ∀ w,
        Relation.ReflTransGen (twoGeneratorIFS.nerveComplex 1 2).Adj
          (twoGenVertex1 1 false) w → w = twoGenVertex1 1 false := by
      intro w hw
      induction hw with
      | refl => rfl
      | @tail a b _ hab ih =>
        subst ih
        have hmem : ({twoGenVertex1 1 false, b} : Finset _) ∈
            (twoGeneratorIFS.nerveComplex 1 2).faces := hab
        rw [faces_twoGeneratorIFS_nerveComplex_one_two] at hmem
        rcases hmem with h1 | h2
        · have hb_in : b ∈ ({twoGenVertex1 1 false} : Finset _) := by
            rw [← h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact Finset.mem_singleton.mp hb_in
        · have ha_in : twoGenVertex1 1 false ∈ ({twoGenVertex1 1 true} : Finset _) := by
            rw [← h2]; exact Finset.mem_insert_self _ _
          exact False.elim (by
            have heq := Finset.mem_singleton.mp ha_in
            rw [twoGenVertex1_def, twoGenVertex1_def] at heq
            exact Bool.false_ne_true (stageWordSingle_inj.mp heq))
    have heq_tf := heq_vert _ hrel
    rw [twoGenVertex1_def, twoGenVertex1_def] at heq_tf
    exact Bool.false_ne_true (stageWordSingle_inj.mp heq_tf).symm
  exact ⟨h01, h02, hbij, hnot12⟩

end ConverseCounterexample

/-! ### 2. Connectedness, local connectedness, and path-connected components (`cor:SuffConn`,
`cor:CompIsPathCon`, `res:PathConn`) -/

section PathConnectedness

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Finite (I r)] [∀ r, Nonempty (I r)]

/-- **Corollary 5.4 (`cor:SuffConn`)**: if $\mathcal{N}_{k, k+1}$ is connected for every
$k \ge 0$, then `Φ.limitSet` is connected. -/
theorem NonautonomousIFS.isConnected_limitSet_of_forall_nerve_succ
    (hconn : ∀ k : ℕ,
      (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    _root_.IsConnected Φ.limitSet := by
  classical
  rw [Φ.isConnected_limitSet_iff_nerveComplex]
  intro m
  induction m with
  | zero => exact hconn 0
  | succ m ih =>
    have hbij := Φ.nerveComponentsProj_bijective_of_isConnectedComplex
      (Nat.zero_le (m + 1)) (hconn (m + 1))
    rw [isConnectedComplex_iff] at ih ⊢
    exact ⟨⟨Φ.nerveVertex 0 (m + 2) (Classical.arbitrary _)⟩,
      ⟨fun c₁ c₂ ↦ hbij.1 (@Subsingleton.elim _ ih.2 _ _)⟩⟩

omit [∀ r, Finite (I r)] in
private lemma shift_nerveComplex_isConnectedComplex (j k : ℕ)
    (hconn :
      (Φ.nerveComplex (j + k) (j + (k + 1))).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    ((Φ.shift j).nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex := by
  classical
  let e := stageWordShiftEquiv I j k (k + 1)
  have hpiece : ∀ u : StageWord (fun m ↦ I (j + m)) k (k + 1),
      (Φ.shift j).stagePiece k (k + 1) u = Φ.stagePiece (j + k) (j + (k + 1)) (e u) := fun u ↦ by
    rw [NonautonomousIFS.stagePiece_def, NonautonomousIFS.stagePiece_def,
      Φ.stageMap_shift j k (k + 1) u, Φ.shiftedLimitSet_shift j (k + 1)]
  rw [isConnectedComplex_iff_isConnected] at hconn ⊢
  refine ⟨⟨Classical.arbitrary _, ((Φ.shift j).nerveComplex k (k + 1)).singleton_mem _⟩,
    fun u _ v hv ↦ ?_⟩
  clear hv
  have hrel := hconn.2 (e u) ((Φ.nerveComplex _ _).singleton_mem _)
    (e v) ((Φ.nerveComplex _ _).singleton_mem _)
  have hback : ∀ (a b : StageWord I (j + k) (j + (k + 1))),
      Relation.ReflTransGen (Φ.nerveComplex (j + k) (j + (k + 1))).Adj a b →
      Relation.ReflTransGen ((Φ.shift j).nerveComplex k (k + 1)).Adj (e.symm a) (e.symm b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      refine ih.tail ?_
      change ({e.symm c, e.symm d} : Finset _) ∈ (Φ.shift j).nerveComplex k (k + 1)
      rw [(Φ.shift j).pair_mem_nerveComplex_iff, hpiece, hpiece,
        e.apply_symm_apply, e.apply_symm_apply]
      exact (Φ.pair_mem_nerveComplex_iff).mp hcd
  simpa [e.symm_apply_apply] using hback (e u) (e v) hrel

/-- Shifted version of Corollary 5.4: if $\mathcal{N}_{r, r+1}$ is connected for all $r \ge j$,
then the shifted limit set $J_j$ is connected. -/
theorem NonautonomousIFS.isConnected_shiftedLimitSet_of_forall_ge {j : ℕ}
    (hconn : ∀ r : ℕ, j ≤ r →
      (Φ.nerveComplex r (r + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    _root_.IsConnected (Φ.shiftedLimitSet j) := by
  classical
  rw [Φ.shiftedLimitSet_def]
  exact (Φ.shift j).isConnected_limitSet_of_forall_nerve_succ fun k ↦
    shift_nerveComplex_isConnectedComplex Φ j k (hconn (j + k) (Nat.le_add_right j k))

/-- When $\mathcal{N}_{k, k+1}$ is connected for all $k > 0$, evaluation at level $1$ yields a
bijection $\mathrm{Con}(J) \simeq \mathrm{Con}(\mathcal{N}_{0, 1})$. -/
def NonautonomousIFS.connectedComponentsEquivFirstNerve
    (hconn : ∀ m : ℕ,
      (Φ.nerveComplex (m + 1) (m + 2)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    ConnectedComponents ↥Φ.limitSet ≃ Φ.NerveComponents 0 1 := by
  classical
  have hbij : ∀ m : ℕ,
      Function.Bijective (Φ.nerveComponentsProj (Nat.zero_le (m + 1))) := fun m ↦
    Φ.nerveComponentsProj_bijective_of_isConnectedComplex (Nat.zero_le (m + 1)) (hconn m)
  let stepEquiv (m : ℕ) :=
    Equiv.ofBijective (Φ.nerveComponentsProj (Nat.zero_le (m + 1))) (hbij m)
  let limEquiv : Φ.NerveComponentInverseLimit ≃ Φ.NerveComponents 0 1 :=
    Equiv.ofBijective (fun t ↦ t.1 0)
      ⟨fun t₁ t₂ h0 ↦ by
        apply Subtype.ext; funext m
        induction m with
        | zero => exact h0
        | succ m ih => exact (hbij m).1 (by rw [t₁.2 m, t₂.2 m, ih]),
       fun c₀ ↦ by
        let buildThread : (m : ℕ) → Φ.NerveComponents 0 (m + 1) := fun m ↦
          Nat.rec c₀ (fun k prev ↦ (stepEquiv k).symm prev) m
        refine ⟨⟨buildThread, fun m ↦ ?_⟩, rfl⟩
        simpa only [buildThread, stepEquiv, Equiv.ofBijective_apply] using
          (stepEquiv m).apply_symm_apply (buildThread m)⟩
  exact Φ.connectedComponentsEquivNerveInverseLimit.trans limEquiv

/-- **Corollary 5.5 (`cor:CompIsPathCon`)**: if $\mathcal{N}_{k, k+1}$ is connected for every
$k > 0$, then `↥Φ.limitSet` is locally connected, has only finitely many connected components, and
every connected component `connectedComponent x` (`x : ↥Φ.limitSet`) is locally connected,
path-connected, and a continuous image of `unitInterval`. -/
theorem NonautonomousIFS.locallyConnected_and_components_pathConnected
    (hconn : ∀ m : ℕ,
      (Φ.nerveComplex (m + 1) (m + 2)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    LocallyConnectedSpace ↥Φ.limitSet ∧
      Finite (ConnectedComponents ↥Φ.limitSet) ∧
      (∀ x : ↥Φ.limitSet,
        LocallyConnectedSpace ↥(connectedComponent x) ∧
          IsPathConnected (connectedComponent x) ∧
          ∃ g : unitInterval → ↥Φ.limitSet,
            Continuous g ∧ Set.range g = connectedComponent x) := by
  have hshift_conn : ∀ m : ℕ, _root_.IsConnected (Φ.shiftedLimitSet (m + 1)) := fun m ↦
    Φ.isConnected_shiftedLimitSet_of_forall_ge fun r hr ↦ by
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = d + 1 := ⟨r - 1, by omega⟩
      exact hconn d
  have hloc : LocallyConnectedSpace ↥Φ.limitSet :=
    Φ.locallyConnectedSpace_limitSet_of_frequently_connected
      (Filter.Frequently.of_forall hshift_conn)
  have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
  have _ : Finite (Φ.nerveComplex 0 1).toPreAbstractSimplicialComplex.vertices := Set.toFinite _
  have hfin : Finite (ConnectedComponents ↥Φ.limitSet) :=
    Finite.of_equiv _ (Φ.connectedComponentsEquivFirstNerve hconn).symm
  refine ⟨hloc, hfin, fun x ↦
    ⟨TopologicalSpace.locallyConnectedSpace_connectedComponent x,
      TopologicalSpace.isPathConnected_connectedComponent_of_compact_locallyConnected x,
      TopologicalSpace.exists_continuous_surjective_unitInterval_connectedComponent x⟩⟩

/-- Natural bijection $\mathrm{pCon}(J) \simeq \mathrm{Con}(J)$ when $\mathcal{N}_{k, k+1}$ is
connected for every $k > 0$ (`res:PathConn`). -/
def NonautonomousIFS.pathConnectedComponentsEquivConnectedComponents
    (hconn : ∀ m : ℕ,
      (Φ.nerveComplex (m + 1) (m + 2)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    PathConnectedComponents ↥Φ.limitSet ≃ ConnectedComponents ↥Φ.limitSet := by
  have hmain := Φ.locallyConnected_and_components_pathConnected hconn
  refine Equiv.ofBijective
    (Quot.lift ConnectedComponents.mk fun x y (hxy : Joined x y) ↦
      ConnectedComponents.coe_eq_coe'.mpr <|
        (isPreconnected_range hxy.symm.somePath.continuous).subset_connectedComponent
          ⟨0, hxy.symm.somePath.source⟩ ⟨1, hxy.symm.somePath.target⟩)
    ⟨?_, ?_⟩
  · intro p₁ p₂ hp
    rcases Quot.exists_rep p₁ with ⟨x, rfl⟩
    rcases Quot.exists_rep p₂ with ⟨y, rfl⟩
    change PathConnectedComponents.mk x = PathConnectedComponents.mk y
    rw [PathConnectedComponents.mk_eq_iff]
    have hxy : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp hp
    exact ((hmain.2.2 y).2.1.joinedIn x hxy y mem_connectedComponent).joined
  · intro C
    rcases ConnectedComponents.surjective_coe C with ⟨x, rfl⟩
    exact ⟨PathConnectedComponents.mk x, rfl⟩

/-- **Main Result E (`res:PathConn`, `L323–331`)**: overlap-chain formulation on $I^{(k+1)}$:
if for every $k > 0$ (`k = m + 1`) and every $i, i' \in I^{(k+1)}$, there is a finite overlap
chain between $f^{(k+1)}_i(J_{k+1})$ and $f^{(k+1)}_{i'}(J_{k+1})$, then $J$ is locally connected
with finitely many connected components, each path-connected; if the condition also holds at
$k = 0$, then $J$ is path-connected. -/
theorem NonautonomousIFS.pathConnected_of_step_overlapChains
    (hstep_pos : ∀ (m : ℕ) (i i' : I (m + 1)),
      Relation.ReflTransGen
        (fun a b : I (m + 1) ↦
          ((Φ.map (m + 1) a '' Φ.shiftedLimitSet (m + 2)) ∩
            (Φ.map (m + 1) b '' Φ.shiftedLimitSet (m + 2))).Nonempty) i i') :
    LocallyConnectedSpace ↥Φ.limitSet ∧
      Finite (ConnectedComponents ↥Φ.limitSet) ∧
      (∀ x : ↥Φ.limitSet, IsPathConnected (connectedComponent x)) ∧
      ((∀ i i' : I 0,
        Relation.ReflTransGen
          (fun a b : I 0 ↦
            ((Φ.map 0 a '' Φ.shiftedLimitSet 1) ∩
              (Φ.map 0 b '' Φ.shiftedLimitSet 1)).Nonempty) i i') →
        IsPathConnected Φ.limitSet) := by
  classical
  have to_nerve : ∀ (k : ℕ),
      (∀ i i' : I k,
        Relation.ReflTransGen
          (fun a b : I k ↦
            ((Φ.map k a '' Φ.shiftedLimitSet (k + 1)) ∩
              (Φ.map k b '' Φ.shiftedLimitSet (k + 1))).Nonempty) i i') →
      (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex := by
    intro k hk
    rw [isConnectedComplex_iff_isConnected]
    refine ⟨⟨Classical.arbitrary _, (Φ.nerveComplex k (k + 1)).singleton_mem _⟩,
      fun u _ v hv ↦ ?_⟩
    clear hv
    let e := stageWordOneEquiv I k
    have hchain := hk (e u) (e v)
    have hlift : ∀ (a b : I k),
        Relation.ReflTransGen
          (fun x y : I k ↦
            ((Φ.map k x '' Φ.shiftedLimitSet (k + 1)) ∩
              (Φ.map k y '' Φ.shiftedLimitSet (k + 1))).Nonempty) a b →
        Relation.ReflTransGen (Φ.nerveComplex k (k + 1)).Adj (e.symm a) (e.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        refine ih.tail ?_
        change ({e.symm c, e.symm d} : Finset _) ∈ Φ.nerveComplex k (k + 1)
        rw [Φ.pair_mem_nerveComplex_iff, stageWordOneEquiv_symm_apply,
          stageWordOneEquiv_symm_apply, NonautonomousIFS.stagePiece_def,
          NonautonomousIFS.stagePiece_def, Φ.stageMap_stageWordSingle,
          Φ.stageMap_stageWordSingle]
        exact hcd
    simpa [e, Equiv.symm_apply_apply] using hlift (e u) (e v) hchain
  have hconn_pos : ∀ m : ℕ,
      (Φ.nerveComplex (m + 1) (m + 2)).toPreAbstractSimplicialComplex.IsConnectedComplex :=
    fun m ↦ to_nerve (m + 1) (hstep_pos m)
  obtain ⟨hloc, hfin, hcomp⟩ := Φ.locallyConnected_and_components_pathConnected hconn_pos
  refine ⟨hloc, hfin, fun x ↦ (hcomp x).2.1, fun h0 ↦ ?_⟩
  have hall : ∀ k : ℕ,
      (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex
    | 0 => to_nerve 0 h0
    | m + 1 => hconn_pos m
  have hJ_conn : _root_.IsConnected Φ.limitSet := Φ.isConnected_limitSet_of_forall_nerve_succ hall
  have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
  have _ : ConnectedSpace ↥Φ.limitSet := isConnected_iff_connectedSpace.mp hJ_conn
  have _ : PathConnectedSpace ↥Φ.limitSet :=
    TopologicalSpace.pathConnectedSpace_of_compact_locallyConnected ↥Φ.limitSet
  have himg : Φ.limitSet = Subtype.val '' (Set.univ : Set ↥Φ.limitSet) := by
    rw [Set.image_univ, Subtype.range_coe]
  rw [himg]
  exact isPathConnected_univ.image continuous_subtype_val

end PathConnectedness

/-! ### 3. Surjectivity of $\phi_* : H_1(\mathcal{N}_{0,k+1}) \to H_1(\mathcal{N}_{0,k})$
(`lem:H1surj`) -/

section H1Surjectivity

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]

private lemma exists_chain_connecting_suffix {j k : ℕ} (hjk : j ≤ k)
    (hconn : (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex)
    (G : Type w) [AddCommGroup G] (u : StageWord I j k)
    (w₀ w : StageWord I k (k + 1)) (g : G) :
    ∃ τ : (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.OrientedChain G 1,
      orientedChainMap (Φ.nerveProj hjk) G 1 τ = 0 ∧
      (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.orientedBoundary G 0 τ =
        (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u w,
            (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g -
        (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u w₀,
            (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g := by
  let Nstep := (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex
  let Ntop := (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex
  let Nbot := (Φ.nerveComplex j k).toPreAbstractSimplicialComplex
  let sw : Nstep.OrderedSimplex 0 :=
    OrderedSimplex.ofVertex ⟨w, (Φ.nerveComplex k (k + 1)).singleton_mem w⟩
  let sw₀ : Nstep.OrderedSimplex 0 :=
    OrderedSimplex.ofVertex ⟨w₀, (Φ.nerveComplex k (k + 1)).singleton_mem w₀⟩
  have hzero_eq : (Submodule.Quotient.mk
      ⟨Nstep.orientedSimplexChain G sw g, LinearMap.mem_ker.mpr rfl⟩ :
        Nstep.OrientedHomology G 0) =
      Submodule.Quotient.mk ⟨Nstep.orientedSimplexChain G sw₀ g, LinearMap.mem_ker.mpr rfl⟩ := by
    apply (hconn.orientedHomologyZeroEquiv G).injective
    rw [hconn.orientedHomologyZeroEquiv_mk_orientedSimplexChain G sw g,
      hconn.orientedHomologyZeroEquiv_mk_orientedSimplexChain G sw₀ g]
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, LinearMap.mem_range] at hzero_eq
  rcases hzero_eq with ⟨γ, hγ⟩
  have hγ' : Nstep.orientedBoundary G 0 γ =
      Nstep.orientedSimplexChain G sw g - Nstep.orientedSimplexChain G sw₀ g := hγ
  let ξ := Φ.xiSimplicialMap hjk (Nat.le_succ k) u
  refine ⟨orientedChainMap ξ G 1 γ, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← orientedChainMap_comp]
    have hconst : (Φ.nerveProj hjk).comp ξ =
        SimplicialMap.const Nstep Nbot u ((Φ.nerveComplex j k).singleton_mem u) := by
      refine DFunLike.ext _ _ fun v ↦ ?_
      simp only [ξ, SimplicialMap.comp_apply, Φ.nerveProj_apply, Φ.xiSimplicialMap_apply,
        SimplicialMap.const_apply]
      conv_lhs => rw [← (stageWordOneEquiv I k).symm_apply_apply v, stageWordOneEquiv_symm_apply]
      rw [← stageWordSnoc_def, phiVertex_stageWordSnoc]
    rw [hconst, orientedChainMap_const_succ, LinearMap.zero_apply]
  · have hcomm := LinearMap.congr_fun (orientedBoundary_comp_orientedChainMap ξ G 0) γ
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hγ', map_sub, orientedChainMap_orientedSimplexChain,
      orientedChainMap_orientedSimplexChain]
    have hc₁ : ξ ∘ ⇑sw = ⇑(OrderedSimplex.ofVertex
        (⟨xiVertex hjk (Nat.le_succ k) u w,
          (Φ.nerveComplex j (k + 1)).singleton_mem _⟩ : Ntop.vertices)) := by
      ext i; fin_cases i; simp [ξ, sw]
    have hc₂ : ξ ∘ ⇑sw₀ = ⇑(OrderedSimplex.ofVertex
        (⟨xiVertex hjk (Nat.le_succ k) u w₀,
          (Φ.nerveComplex j (k + 1)).singleton_mem _⟩ : Ntop.vertices)) := by
      ext i; fin_cases i; simp [ξ, sw₀]
    rw [hc₁, hc₂, Ntop.orientedTupleChain_coe_orderedSimplex,
      Ntop.orientedTupleChain_coe_orderedSimplex]

/-- **Lemma 5.6 (`lem:H1surj`)**: for any $j \le k$ (in particular $j = 0, k > 0$) and any
abelian group `G`, if $\mathcal{N}_{k, k+1}$ is connected, then
$\phi_* : H_1(\mathcal{N}_{j, k+1}; G) \to H_1(\mathcal{N}_{j, k}; G)$ is surjective. -/
theorem NonautonomousIFS.nerveProj_orientedHomology_one_surjective
    {j k : ℕ} (hjk : j ≤ k)
    (hconn : (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex)
    (G : Type w) [AddCommGroup G] :
    Function.Surjective (orientedHomologyMap (Φ.nerveProj hjk) G 1) := by
  let _ : LinearOrder (StageWord I j k) := IsWellOrder.linearOrder WellOrderingRel
  let Ntop := (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex
  let Nbot := (Φ.nerveComplex j k).toPreAbstractSimplicialComplex
  let w₀ : StageWord I k (k + 1) := stageWordSingle k (Classical.arbitrary (I k))
  let vSec : Nbot.OrientedChain G 0 →ₗ[ℤ] Ntop.OrientedChain G 0 :=
    liftOrientedChain
      (fun s ↦ AddMonoidHom.mk'
        (fun g ↦ Ntop.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) (s 0) w₀,
            (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g)
        (Ntop.orientedSimplexChain_add G _))
      (fun s σ g ↦ by
        have hσ1 : σ = 1 := Equiv.ext fun i ↦ (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
        subst hσ1
        simp)
  have hvSec_vertex : ∀ (u : StageWord I j k) (g : G),
      vSec (Nbot.orientedTupleChain G ![u] g) =
        Ntop.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u w₀,
            (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g := fun u g ↦ by
    let su : Nbot.OrderedSimplex 0 :=
      OrderedSimplex.ofVertex ⟨u, (Φ.nerveComplex j k).singleton_mem u⟩
    have hsu : (![u] : Fin 1 → StageWord I j k) = ⇑su := by ext i; fin_cases i; simp [su]
    rw [hsu, Nbot.orientedTupleChain_coe_orderedSimplex]
    dsimp only [vSec]
    rw [liftOrientedChain_apply, AddMonoidHom.mk'_apply]
    simp [su]
  have cell_lift : ∀ (c : Nbot.FaceCell 1) (g : G),
      ∃ y : Ntop.OrientedChain G 1,
        orientedChainMap (Φ.nerveProj hjk) G 1 y =
          (Nbot.orientedChainEquivFaceCell G 1).symm (Finsupp.single c g) ∧
        Ntop.orientedBoundary G 0 y =
          vSec (Nbot.orientedBoundary G 0
            ((Nbot.orientedChainEquivFaceCell G 1).symm (Finsupp.single c g))) := by
    intro c g
    let emb := c.1.1.orderEmbOfFin c.2
    let u₀ := emb 0
    let u₁ := emb 1
    have hu_ne : u₀ ≠ u₁ := fun h ↦ Fin.zero_ne_one (emb.injective h)
    have hpair_eq : ({u₀, u₁} : Finset (StageWord I j k)) = c.1.1 := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [c.2, Finset.card_pair hu_ne])
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.orderEmbOfFin_mem c.1.1 c.2 0
      · rw [Finset.mem_singleton.mp hx1]; exact Finset.orderEmbOfFin_mem c.1.1 c.2 1
    have hpair_mem : ({u₀, u₁} : Finset _) ∈ Φ.nerveComplex j k := hpair_eq.symm ▸ c.1.2
    obtain ⟨σ', hσ'_mem, -, hσ'_img⟩ := Φ.nerveProj_surjective_simplices hjk hpair_mem
    have hu₀_img : u₀ ∈ σ'.image (Φ.nerveProj hjk) := by
      rw [hσ'_img]; exact Finset.mem_insert_self _ _
    have hu₁_img : u₁ ∈ σ'.image (Φ.nerveProj hjk) := by
      rw [hσ'_img]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_image.mp hu₀_img with ⟨uLift₀, huLift₀_σ, huLift₀_phi⟩
    rcases Finset.mem_image.mp hu₁_img with ⟨uLift₁, huLift₁_σ, huLift₁_phi⟩
    have huLift_ne : uLift₀ ≠ uLift₁ :=
      fun h ↦ hu_ne (huLift₀_phi.symm.trans ((congrArg _ h).trans huLift₁_phi))
    have hpair_top : ({uLift₀, uLift₁} : Finset _) ∈ Ntop :=
      ((Φ.nerveComplex j (k + 1)).isRelLowerSet_faces hσ'_mem).2
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact huLift₀_σ
          · rw [Finset.mem_singleton.mp hx1]; exact huLift₁_σ)
        ⟨uLift₀, Finset.mem_insert_self _ _⟩
    have himg_top : Finset.univ.image ![uLift₀, uLift₁] ∈ Ntop := by
      have heq : Finset.univ.image ![uLift₀, uLift₁] = {uLift₀, uLift₁} := by
        ext x; simp [Fin.exists_fin_two, eq_comm]
      exact heq ▸ hpair_top
    let w'₀ := stageWordSingle k (lastCoord hjk uLift₀)
    let w'₁ := stageWordSingle k (lastCoord hjk uLift₁)
    have huLift₀_phi' : phiVertex hjk uLift₀ = u₀ := by rwa [Φ.nerveProj_apply] at huLift₀_phi
    have huLift₁_phi' : phiVertex hjk uLift₁ = u₁ := by rwa [Φ.nerveProj_apply] at huLift₁_phi
    have hxi₀ : xiVertex hjk (Nat.le_succ k) u₀ w'₀ = uLift₀ := by
      dsimp only [w'₀]
      rw [← stageWordSnoc_def, ← huLift₀_phi', stageWordSnoc_phiVertex_lastCoord]
    have hxi₁ : xiVertex hjk (Nat.le_succ k) u₁ w'₁ = uLift₁ := by
      dsimp only [w'₁]
      rw [← stageWordSnoc_def, ← huLift₁_phi', stageWordSnoc_phiVertex_lastCoord]
    obtain ⟨τ₀, hτ₀_proj, hτ₀_bd⟩ :=
      exists_chain_connecting_suffix Φ hjk hconn G u₀ w₀ w'₀ g
    obtain ⟨τ₁, hτ₁_proj, hτ₁_bd⟩ :=
      exists_chain_connecting_suffix Φ hjk hconn G u₁ w₀ w'₁ g
    let e_chain := Ntop.orientedTupleChain G ![uLift₀, uLift₁] g
    refine ⟨e_chain - τ₁ + τ₀, ?_, ?_⟩
    · rw [map_add, map_sub, hτ₁_proj, hτ₀_proj, sub_zero, add_zero,
        Nbot.orientedChainEquivFaceCell_symm_single,
        orientedChainMap_orientedTupleChain_of_forall_mem (Φ.nerveProj hjk) G
          ⟨{uLift₀, uLift₁}, hpair_top, fun i ↦ by fin_cases i <;> simp⟩ g]
      have hcomp_emb : Φ.nerveProj hjk ∘ ![uLift₀, uLift₁] = ⇑emb := by
        ext i; fin_cases i
        · exact huLift₀_phi
        · exact huLift₁_phi
      rw [hcomp_emb]
    · rw [map_add, map_sub, hτ₁_bd, hτ₀_bd,
        Ntop.orientedBoundary_orientedTupleChain G himg_top, Fin.sum_univ_two,
        Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
      have hf0 : (![uLift₀, uLift₁] ∘ (0 : Fin 2).succAbove) = ![uLift₁] := by
        ext i; fin_cases i; rfl
      have hf1 : (![uLift₀, uLift₁] ∘ (1 : Fin 2).succAbove) = ![uLift₀] := by
        ext i; fin_cases i; rfl
      have ht₁ : Ntop.orientedTupleChain G ![uLift₁] g =
          Ntop.orientedSimplexChain G
            (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u₁ w'₁,
              (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g := by
        have hcoe : (![uLift₁] : Fin 1 → _) = ⇑(OrderedSimplex.ofVertex
            (⟨xiVertex hjk (Nat.le_succ k) u₁ w'₁,
              (Φ.nerveComplex j (k + 1)).singleton_mem _⟩ : Ntop.vertices)) := by
          ext i; fin_cases i; simp [hxi₁]
        rw [hcoe, Ntop.orientedTupleChain_coe_orderedSimplex]
      have ht₀ : Ntop.orientedTupleChain G ![uLift₀] g =
          Ntop.orientedSimplexChain G
            (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u₀ w'₀,
              (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g := by
        have hcoe : (![uLift₀] : Fin 1 → _) = ⇑(OrderedSimplex.ofVertex
            (⟨xiVertex hjk (Nat.le_succ k) u₀ w'₀,
              (Φ.nerveComplex j (k + 1)).singleton_mem _⟩ : Ntop.vertices)) := by
          ext i; fin_cases i; simp [hxi₀]
        rw [hcoe, Ntop.orientedTupleChain_coe_orderedSimplex]
      have himg_bot : Finset.univ.image ⇑emb ∈ Nbot := by
        have heq : Finset.univ.image ⇑emb = {u₀, u₁} := by
          ext x; simp [Fin.exists_fin_two, u₀, u₁, eq_comm]
        exact heq ▸ hpair_mem
      have hb0 : (⇑emb ∘ (0 : Fin 2).succAbove) = ![u₁] := by ext i; fin_cases i; rfl
      have hb1 : (⇑emb ∘ (1 : Fin 2).succAbove) = ![u₀] := by ext i; fin_cases i; rfl
      rw [hf0, hf1, ht₁, ht₀, Nbot.orientedChainEquivFaceCell_symm_single,
        Nbot.orientedBoundary_orientedTupleChain G himg_bot, Fin.sum_univ_two,
        Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
        hb0, hb1, map_add, map_neg, hvSec_vertex u₁ g, hvSec_vertex u₀ g]
      abel
  -- Lift an arbitrary 1-cycle by linearity over `Finsupp.induction_linear` (not even needing `ℤ`
  -- linearity of `cell_lift`, only additivity via `Finsupp.induction`!):
  intro x
  rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨z, hz⟩, rfl⟩
  have hex_lift : ∀ f : Nbot.FaceCell 1 →₀ G,
      ∃ y : Ntop.OrientedChain G 1,
        orientedChainMap (Φ.nerveProj hjk) G 1 y =
          (Nbot.orientedChainEquivFaceCell G 1).symm f ∧
        Ntop.orientedBoundary G 0 y =
          vSec (Nbot.orientedBoundary G 0
            ((Nbot.orientedChainEquivFaceCell G 1).symm f)) := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨y₁, hy₁_p, hy₁_b⟩
      rcases ih₂ with ⟨y₂, hy₂_p, hy₂_b⟩
      exact ⟨y₁ + y₂, by rw [map_add, map_add, hy₁_p, hy₂_p],
        by rw [map_add, map_add, map_add, map_add, hy₁_b, hy₂_b]⟩
    | single c g => exact cell_lift c g
  obtain ⟨y, hy_proj, hy_bd⟩ := hex_lift (Nbot.orientedChainEquivFaceCell G 1 z)
  rw [LinearEquiv.symm_apply_apply] at hy_proj hy_bd
  have hz_bd : Nbot.orientedBoundary G 0 z = 0 := by
    rwa [LinearMap.mem_ker, Nbot.orientedOutBoundary_succ] at hz
  have hy_ker : y ∈ LinearMap.ker (Ntop.orientedOutBoundary G 1) := by
    rw [LinearMap.mem_ker, Ntop.orientedOutBoundary_succ, hy_bd, hz_bd, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨y, hy_ker⟩, ?_⟩
  rw [orientedHomologyMap_mk]
  congr 1; exact Subtype.ext hy_proj

/-- Integral specialization of Lemma 5.6 (`lem:H1surj`) at $j = 0$: if $\mathcal{N}_{k, k+1}$ is
connected, then $\phi_* : H_1(\mathcal{N}_{0, k+1}; \mathbb{Z}) \to
H_1(\mathcal{N}_{0, k}; \mathbb{Z})$ is surjective. -/
theorem NonautonomousIFS.nerveProj_orientedHomology_one_int_surjective {k : ℕ}
    (hconn : (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex) :
    Function.Surjective (orientedHomologyMap (Φ.nerveProj (Nat.zero_le k)) ℤ 1) :=
  Φ.nerveProj_orientedHomology_one_surjective (Nat.zero_le k) hconn ℤ

end H1Surjectivity

/-! ### 4. Direct-sum homology of $\mathcal{M}_{j,k,\ell}$ (`lem:homologyOfMjkl`) and exact
sequence of $(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$ (`th:exact`, `res:exact`) -/

section SubcomplexHomologyAndExactSequence

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]

/-- Simplicial map $\xi_u : \mathcal{N}_{k,\ell} \to \mathcal{M}_{j,k,\ell}$ landing in the
$(j, k, \ell)$-subcomplex (`lem:homologyOfMjkl`). -/
def NonautonomousIFS.xiToSubcomplexMjkl {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord I j k) :
    SimplicialMap (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex
      (Φ.subcomplexMjkl hjk hkℓ) :=
  (SimplicialMap.toImage (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex
    (xiVertex hjk hkℓ u)).codomainExtend (Φ.xiImageSubcomplex_le_subcomplexMjkl hjk hkℓ u)

private def subcomplexMjklEqEquiv {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨆ u : StageWord I j k,
      (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u)).OrientedHomology
        G q ≃ₗ[ℤ]
      (Φ.subcomplexMjkl hjk hkℓ).OrientedHomology G q :=
  { (orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).ge G q) with
    invFun := orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).le G q
    left_inv := fun x ↦ by
      rw [LinearMap.toFun_eq_coe]
      have hc : (orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).le G q).comp
          (orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).ge G q) = LinearMap.id := by
        rw [orientedInclusionHomologyMap_eq_orientedHomologyMap,
          orientedInclusionHomologyMap_eq_orientedHomologyMap, ← orientedHomologyMap_comp]
        have hid : (SimplicialMap.inclusion (Φ.subcomplexMjkl_def hjk hkℓ).le).comp
            (SimplicialMap.inclusion (Φ.subcomplexMjkl_def hjk hkℓ).ge) =
            SimplicialMap.id _ := DFunLike.ext _ _ fun _ ↦ by simp
        rw [hid, orientedHomologyMap_id]
      exact LinearMap.congr_fun hc x
    right_inv := fun x ↦ by
      rw [LinearMap.toFun_eq_coe]
      have hc : (orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).ge G q).comp
          (orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).le G q) = LinearMap.id := by
        rw [orientedInclusionHomologyMap_eq_orientedHomologyMap,
          orientedInclusionHomologyMap_eq_orientedHomologyMap, ← orientedHomologyMap_comp]
        have hid : (SimplicialMap.inclusion (Φ.subcomplexMjkl_def hjk hkℓ).ge).comp
            (SimplicialMap.inclusion (Φ.subcomplexMjkl_def hjk hkℓ).le) =
            SimplicialMap.id (Φ.subcomplexMjkl hjk hkℓ) := DFunLike.ext _ _ fun _ ↦ by simp
        rw [hid, orientedHomologyMap_id]
      exact LinearMap.congr_fun hc x }

@[simp] private theorem subcomplexMjklEqEquiv_apply {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ)
    (y : (⨆ u : StageWord I j k,
      (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u)).OrientedHomology
        G q) :
    subcomplexMjklEqEquiv Φ hjk hkℓ G q y =
      orientedInclusionHomologyMap (Φ.subcomplexMjkl_def hjk hkℓ).ge G q y := by
  rfl

private theorem pairwise_disjoint_xiImage {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) :
    Pairwise fun u v : StageWord I j k ↦
      Disjoint
        ((Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ u)).vertices
        ((Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.map (xiVertex hjk hkℓ v)).vertices :=
  fun _ _ hu ↦ Φ.disjoint_vertices_xiImageSubcomplex hjk hkℓ hu

/-- **Lemma 5.8 (`lem:homologyOfMjkl`)**: for $0 \le j \le k \le \ell$ (in particular
$0 \le j < k < \ell$) and any abelian group `G` and degree `q : ℕ`, the direct sum of the maps
$(\xi_u)_*$ is a canonical isomorphism
$\bigoplus_{u \in V(\mathcal{N}_{j,k})} H_q(\mathcal{N}_{k,\ell}; G) \simeq_{\mathbb{Z}}
H_q(\mathcal{M}_{j,k,\ell}; G)$. -/
def NonautonomousIFS.subcomplexMjklHomologyEquiv {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (⨁ _ : StageWord I j k,
      (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.OrientedHomology G q) ≃ₗ[ℤ]
      (Φ.subcomplexMjkl hjk hkℓ).OrientedHomology G q :=
  (iSupMapOrientedHomologyEquiv (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex
    (fun u ↦ xiVertex_injective hjk hkℓ u)
    (pairwise_disjoint_xiImage Φ hjk hkℓ) G q).trans
    (subcomplexMjklEqEquiv Φ hjk hkℓ G q)

@[simp] theorem NonautonomousIFS.subcomplexMjklHomologyEquiv_lof {j k ℓ : ℕ}
    (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (G : Type w) [AddCommGroup G] (q : ℕ)
    (u : StageWord I j k)
    (x : (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.OrientedHomology G q) :
    Φ.subcomplexMjklHomologyEquiv hjk hkℓ G q
        (DirectSum.lof ℤ (StageWord I j k)
          (fun _ ↦ (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.OrientedHomology G q) u x) =
      orientedHomologyMap (Φ.xiToSubcomplexMjkl hjk hkℓ u) G q x := by
  rw [subcomplexMjklHomologyEquiv, LinearEquiv.trans_apply, subcomplexMjklEqEquiv_apply,
    iSupMapOrientedHomologyEquiv_lof, orientedInclusionHomologyMap_eq_orientedHomologyMap,
    ← LinearMap.comp_apply, ← orientedHomologyMap_comp]
  congr 2; refine DFunLike.ext _ _ fun b ↦ ?_; simp [NonautonomousIFS.xiToSubcomplexMjkl]

/-- Rank formula $\mathrm{rk}\, H_q(\mathcal{M}_{j,k,\ell}; \mathbb{Z}) =
\# V(\mathcal{N}_{j,k}) \cdot \mathrm{rk}\, H_q(\mathcal{N}_{k,\ell}; \mathbb{Z})$ when the stage
alphabets are finite and $H_q(\mathcal{N}_{k,\ell}; \mathbb{Z})$ is free (`lem:homologyOfMjkl`). -/
theorem NonautonomousIFS.finrank_subcomplexMjkl_orientedHomology [∀ r, Finite (I r)]
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (q : ℕ)
    [Module.Free ℤ ((Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ q)] :
    Module.finrank ℤ ((Φ.subcomplexMjkl hjk hkℓ).OrientedHomology ℤ q) =
      Nat.card (StageWord I j k) *
        Module.finrank ℤ
          ((Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.OrientedHomology ℤ q) := by
  have _ : Finite (StageWord I j k) :=
    inferInstanceAs (Finite (∀ r : Fin (k - j), I (j + r.1)))
  let _ : Fintype (StageWord I j k) := Fintype.ofFinite _
  have _ : Finite (StageWord I k ℓ) :=
    inferInstanceAs (Finite (∀ r : Fin (ℓ - k), I (k + r.1)))
  have _ : Finite (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex.vertices := Set.toFinite _
  rw [Nat.card_eq_fintype_card, Φ.subcomplexMjkl_def]
  exact finrank_iSupMap_orientedHomology
    (Φ.nerveComplex k ℓ).toPreAbstractSimplicialComplex
    (fun u ↦ xiVertex_injective hjk hkℓ u)
    (fun _ _ hu ↦ Φ.disjoint_vertices_xiImageSubcomplex hjk hkℓ hu) q

/-- Relative homology group $H_q(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell}; G)$ of the pair
$(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell})$ (`th:exact`, `res:exact`). -/
abbrev NonautonomousIFS.SubcomplexRelHomology {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ) : Type (max v w) :=
  OrientedRelHomology (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex
    (Φ.subcomplexMjkl hjk hkℓ) (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- Inclusion-induced homomorphism $\iota_* : H_q(\mathcal{M}_{j,k,\ell}; G) \to
H_q(\mathcal{N}_{j,\ell}; G)$ (`th:exact`, `res:exact`). -/
def NonautonomousIFS.subcomplexInclusionHomologyMap {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (Φ.subcomplexMjkl hjk hkℓ).OrientedHomology G q →ₗ[ℤ]
      (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology G q :=
  orientedInclusionHomologyMap (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- Quotient-induced homomorphism $\varpi_* : H_q(\mathcal{N}_{j,\ell}; G) \to
H_q(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell}; G)$ (`th:exact`, `res:exact`). -/
def NonautonomousIFS.subcomplexQuotientHomologyMap {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    (Φ.nerveComplex j ℓ).toPreAbstractSimplicialComplex.OrientedHomology G q →ₗ[ℤ]
      Φ.SubcomplexRelHomology hjk hkℓ G q :=
  orientedRelQuotientHomologyMap (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- Connecting homomorphism $\partial_* : H_{q+1}(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell}; G)
\to H_q(\mathcal{M}_{j,k,\ell}; G)$ (`th:exact`, `res:exact`). -/
def NonautonomousIFS.subcomplexConnectingHomologyMap {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    Φ.SubcomplexRelHomology hjk hkℓ G (q + 1) →ₗ[ℤ]
      (Φ.subcomplexMjkl hjk hkℓ).OrientedHomology G q :=
  orientedConnectingHomologyMap (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- **Theorem 5.9 & Main Result F (`th:exact`, `res:exact`)**, exactness at
$H_q(\mathcal{N}_{j,\ell}; G)$. -/
theorem NonautonomousIFS.subcomplexPair_exact_inclusion_quotient
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Exact (Φ.subcomplexInclusionHomologyMap hjk hkℓ G q)
      (Φ.subcomplexQuotientHomologyMap hjk hkℓ G q) :=
  orientedPair_exact_inclusion_quotient (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- **Theorem 5.9 & Main Result F (`th:exact`, `res:exact`)**, exactness at
$H_{q+1}(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell}; G)$. -/
theorem NonautonomousIFS.subcomplexPair_exact_quotient_connecting
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Exact (Φ.subcomplexQuotientHomologyMap hjk hkℓ G (q + 1))
      (Φ.subcomplexConnectingHomologyMap hjk hkℓ G q) :=
  orientedPair_exact_quotient_connecting (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- **Theorem 5.9 & Main Result F (`th:exact`, `res:exact`)**, exactness at
$H_q(\mathcal{M}_{j,k,\ell}; G)$. -/
theorem NonautonomousIFS.subcomplexPair_exact_connecting_inclusion
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (G : Type w) [AddCommGroup G] (q : ℕ) :
    Function.Exact (Φ.subcomplexConnectingHomologyMap hjk hkℓ G q)
      (Φ.subcomplexInclusionHomologyMap hjk hkℓ G q) :=
  orientedPair_exact_connecting_inclusion (Φ.subcomplexMjkl_le hjk hkℓ) G q

/-- Because $\mathcal{M}_{j,k,\ell}$ and $\mathcal{N}_{j,\ell}$ have the same vertex set
`Set.univ`, $H_0(\mathcal{N}_{j,\ell}, \mathcal{M}_{j,k,\ell}; G) = 0$. -/
theorem NonautonomousIFS.subsingleton_subcomplexRelHomology_zero
    {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ) (G : Type w) [AddCommGroup G] :
    Subsingleton (Φ.SubcomplexRelHomology hjk hkℓ G 0) :=
  subsingleton_orientedRelHomology_zero_of_vertices_eq (Φ.subcomplexMjkl_le hjk hkℓ)
    (by rw [Φ.vertices_subcomplexMjkl hjk hkℓ]; simp) G

end SubcomplexHomologyAndExactSequence

end Papers.arxiv_2510_23255
