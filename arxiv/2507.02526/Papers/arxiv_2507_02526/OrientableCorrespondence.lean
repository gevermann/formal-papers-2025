module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.EulerianWalks
import Mathlib.Tactic.Ring

/-!
# Eulerian Correspondence for De Bruijn and Orientable Sequences

Explicit bijections and graph-theoretic correspondences between periodic window sequences, $k$-ary
de Bruijn sequences, and $k$-ary orientable sequences of order $n$ on one hand, and closed directed
Eulerian circuits in spanning subdigraphs of $B_k(n - 1)$ on the other (`arXiv:2507.02526v1`,
Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Sequence-circuit bijection (`windowSequenceEulerianCircuitEquiv`)**:
   explicit equivalence between $k$-ary $n$-window sequences $S$ with `edgeSubgraph n S = T` and
   closed directed Eulerian trails in $T \le B_k(n - 1)$.
2. **De Bruijn sequences and Eulerian circuits in $B_k(n - 1)$**:
   strong connectivity, degree balance, active-connectivity, and Eulerianity of
   `zmodDeBruijnDigraph`, subgraph characterizations
   `isDeBruijnSequence_iff_isWindowSequence_and_edgeSubgraph_eq` and
   `isDeBruijnSequence_iff_exists_isWindowSequence_and_edgeSubgraph_eq`, the circuit bijection
   `deBruijnSequenceEulerianCircuitEquiv`, and unconditional existence
   `exists_isDeBruijnSequence` for all $k \ge 2$ and $n \ge 2$.
3. **Antisymmetry and the orientable sequence correspondence**:
   `isOrientableSequence_iff_isAntisymmetricSubgraph`,
   `IsOrientableSequence.edgeSubgraph_correspondence`,
   `exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph`,
   `orientableSequence_correspondence`, `orientableSequenceEulerianCircuitEquiv`, shift invariance,
   and concrete `ZMod 3` witnesses.

## Main declarations

- `spanLeHom`, `isEulerianTrail_mapArrowWalk_of_eq`, `windowSequenceEulerianCircuitEquiv`
- `isStronglyConnected_zmodDeBruijnDigraph`, `isBalanced_zmodDeBruijnDigraph`,
  `isActiveConnected_zmodDeBruijnDigraph`, `isEulerianDigraph_zmodDeBruijnDigraph`,
  `isDeBruijnSequence_iff_isWindowSequence_and_edgeSubgraph_eq`,
  `deBruijnSequenceEulerianCircuitEquiv`, `exists_isDeBruijnSequence`
- `isOrientableSequence_iff_isAntisymmetricSubgraph`,
  `IsOrientableSequence.edgeSubgraph_correspondence`,
  `exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph`,
  `orientableSequence_correspondence`, `orientableSequenceEulerianCircuitEquiv`,
  `IsWindowSequence.shift`, `IsOrientableSequence.shift`,
  `exists_distinct_orientableSequences_same_edgeSubgraph_zmod3`

## Source correspondence

Formalizes Section 1.2 (lines 148–152) and Section 3 (`\label{section:Eulerian_cycles}`, lines
817–930) of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`).

## Formalization notes

Formalization note on Section 3.2 Definition 3.2 (`\label{definition:antisymmetric}`, line 849 of
`arXiv:2507.02526v1`):
- Antisymmetry of a subgraph of $B_k(d)$ is stated with $d \ge 2$, whereas Lemma 3.4
  (`\label{lemma:OS_iff_antisymmetric}`, line 868) and Theorem 3.5
  (`\label{theorem:correspondence}`, line 885) apply antisymmetry in $B_k(n - 1)$ for all
  $n \ge 2$ (including $n = 2$, where $d = n - 1 = 1$); `IsAntisymmetricSubgraph k (n - 1)`
  accordingly requires $1 \le d$, covering $n = 2$ without extra hypotheses.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Explicit Sequence-Circuit Bijection in Subgraphs of $B_k(n - 1)$ -/

section SequenceCircuitBijection

/-- Identity-on-vertices digraph homomorphism induced by spanning subdigraph inclusion `D₁ ≤ D₂`. -/
def spanLeHom {V : Type*} {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : D₁.Hom D₂ := ⟨id, @h⟩

@[simp] theorem spanLeHom_apply {V : Type*} {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    spanLeHom h v = v := rfl

/-- Transporting a directed Eulerian trail along an equality of digraphs `D₁ = D₂` via `spanLeHom`
yields a directed Eulerian trail in `D₂`. -/
theorem isEulerianTrail_mapArrowWalk_of_eq {V : Type*} {D₁ D₂ : Digraph V} (hEq : D₁ = D₂)
    {s t : V} {p : TauCeti.ArrowWalk D₁.AdjHom s t} (hp : D₁.IsEulerianTrail p) :
    D₂.IsEulerianTrail ((spanLeHom hEq.le).mapArrowWalk p) := by
  rw [Digraph.isEulerianTrail_iff, Digraph.Hom.arrows_mapArrowWalk]
  refine ⟨hp.nodup_arrows.map ?_, fun b ↦ ?_⟩
  · intro a₁ a₂ h
    exact sigma_adjHom_eq
      (by simpa only [spanLeHom_apply] using congrArg Sigma.fst h)
      (by simpa only [spanLeHom_apply] using congrArg (fun c ↦ c.2.1) h)
  · let a : Σ x y, D₁.AdjHom x y := ⟨b.1, b.2.1, ⟨hEq.ge b.2.2.down⟩⟩
    exact List.mem_map.mpr ⟨a, hp.mem_arrows a, sigma_adjHom_eq rfl rfl⟩

private lemma sigma_arrowWalk_ext {V : Type*} {D : Digraph V}
    {v₁ v₂ : V} {p₁ : TauCeti.ArrowWalk D.AdjHom v₁ v₁}
    {p₂ : TauCeti.ArrowWalk D.AdjHom v₂ v₂} (hvert : p₁.vertices = p₂.vertices) :
    (⟨v₁, p₁⟩ : Σ v, TauCeti.ArrowWalk D.AdjHom v v) = ⟨v₂, p₂⟩ := by
  have hv : v₁ = v₂ := by
    have h1 := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v₁ v₁ p₁
    have h2 := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v₂ v₂ p₂
    exact Option.some.inj (h1.symm.trans ((congrArg List.head? hvert).trans h2))
  subst hv; congr 1; exact TauCeti.ArrowWalk.vertices_injective hvert

private lemma windowClosedWalk_seqOfClosedWalk_eq {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    {hm : 1 ≤ p.arrows.length} (hp : T.IsEulerianTrail p)
    {hS : IsWindowSequence k n T.arcCount (seqOfClosedWalk hn p hm)}
    {hEq : edgeSubgraph n (seqOfClosedWalk hn p hm) = T} :
    (⟨(spanLeHom hEq.le) (seqWindow (n - 1) (seqOfClosedWalk hn p hm) 0),
        (spanLeHom hEq.le).mapArrowWalk (windowClosedWalk hS)⟩ :
      Σ v, TauCeti.ArrowWalk T.AdjHom v v) = ⟨v₀, p⟩ := by
  have hlen : p.arrows.length = T.arcCount := by
    rw [TauCeti.ArrowWalk.length_arrows, hp.length_eq_arcCount]
  apply sigma_arrowWalk_ext
  refine (Digraph.Hom.vertices_mapArrowWalk (spanLeHom hEq.le) (windowClosedWalk hS)).trans ?_
  refine (List.map_id _).trans ((windowClosedWalk hS).vertices_eq_cons_map_target_arrows.trans ?_)
  refine (?_ : _ = v₀ :: p.arrows.map (fun a ↦ a.2.1)).trans
    p.vertices_eq_cons_map_target_arrows.symm
  congr 1
  · have h0 : modFin hm 0 = ⟨0, hm⟩ := modFin_natCast_of_lt hm hm
    rw [seqWindow_pred_seqOfClosedWalk hn hT p hm 0, h0]
    exact closed_arrows_zero_fst p hm
  · refine List.ext_getElem ?_ fun r hr₁ hr₂ ↦ ?_
    · rw [List.length_map, List.length_map, TauCeti.ArrowWalk.length_arrows,
        length_windowClosedWalk, hlen]
    · simp only [List.getElem_map]
      have hr_wc : r < (windowClosedWalk hS).arrows.length := by
        rw [List.length_map] at hr₁; exact hr₁
      have hr_p : r < p.arrows.length := by rw [List.length_map] at hr₂; exact hr₂
      rw [(getElem_arrows_windowClosedWalk hS r hr_wc).2,
        seqWindow_pred_seqOfClosedWalk hn hT p hm ((r : ℤ) + 1),
        ← closed_arrows_modFin_snd p hm (r : ℤ), modFin_natCast_of_lt hm hr_p]

/-- Canonical bijection between `k`-ary `n`-window sequences `S` with `edgeSubgraph n S = T` and
closed directed Eulerian circuits in a spanning subdigraph `T ≤ zmodDeBruijnDigraph k (n - 1)` of
positive arc count (`2 ≤ k`, `2 ≤ n`). -/
noncomputable def windowSequenceEulerianCircuitEquiv {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 2 ≤ n) {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    (hpos : 0 < T.arcCount) :
    {S : ℤ → ZMod k // IsWindowSequence k n T.arcCount S ∧ edgeSubgraph n S = T} ≃
      {c : Σ v₀ : Fin (n - 1) → ZMod k, TauCeti.ArrowWalk T.AdjHom v₀ v₀ //
        T.IsEulerianTrail c.2} where
  toFun S :=
    ⟨⟨(spanLeHom S.2.2.le) (seqWindow (n - 1) S.1 0),
        (spanLeHom S.2.2.le).mapArrowWalk (windowClosedWalk S.2.1)⟩,
      isEulerianTrail_mapArrowWalk_of_eq S.2.2 (isEulerianTrail_windowClosedWalk S.2.1)⟩
  invFun c :=
    ⟨seqOfClosedWalk hn c.1.2
        (by rw [TauCeti.ArrowWalk.length_arrows, c.2.length_eq_arcCount]; omega),
      by
        have hlen : c.1.2.arrows.length = T.arcCount := by
          rw [TauCeti.ArrowWalk.length_arrows, c.2.length_eq_arcCount]
        have hm : 1 ≤ c.1.2.arrows.length := by omega
        refine ⟨?_, edgeSubgraph_seqOfClosedWalk_eq hn hT c.1.2 hm c.2⟩
        simpa only [hlen] using
          isWindowSequence_seqOfClosedWalk hk hn hT c.1.2 hm c.2.nodup_arrows⟩
  left_inv := by
    rintro ⟨S, hS, hEq⟩; apply Subtype.ext; ext i
    let pT := (spanLeHom hEq.le).mapArrowWalk (windowClosedWalk hS)
    have hpT_arrows : pT.arrows = (windowClosedWalk hS).arrows.map
        (fun a ↦ ⟨a.1, a.2.1, ⟨hEq.le a.2.2.down⟩⟩) :=
      Digraph.Hom.arrows_mapArrowWalk (spanLeHom hEq.le) (windowClosedWalk hS)
    have hpT_len : pT.arrows.length = T.arcCount := by
      rw [TauCeti.ArrowWalk.length_arrows, Digraph.Hom.length_mapArrowWalk,
        length_windowClosedWalk]
    have hm : 1 ≤ pT.arrows.length := by omega
    change seqOfClosedWalk hn pT hm i = S i; rw [seqOfClosedWalk_eq_modFin]
    let idx : ℕ := (modFin hm i).1
    have hidx_pT : idx < pT.arrows.length := (modFin hm i).2
    have hr_wc : idx < (windowClosedWalk hS).arrows.length := by
      rw [TauCeti.ArrowWalk.length_arrows, length_windowClosedWalk]; omega
    have hget? : some (pT.arrows[idx]'hidx_pT) =
        ((windowClosedWalk hS).arrows.map (fun a ↦ ⟨a.1, a.2.1, ⟨hEq.le a.2.2.down⟩⟩))[idx]? :=
      (List.getElem?_eq_getElem hidx_pT).symm.trans (congrArg (fun l ↦ l[idx]?) hpT_arrows)
    rw [List.getElem?_map, List.getElem?_eq_getElem hr_wc] at hget?
    have hfst : (pT.arrows[idx]'hidx_pT).1 = ((windowClosedWalk hS).arrows[idx]'hr_wc).1 :=
      congrArg Sigma.fst (Option.some.inj hget?)
    change (pT.arrows[idx]'hidx_pT).1 ⟨0, _⟩ = S i
    rw [hfst, (getElem_arrows_windowClosedWalk hS idx hr_wc).1]
    have hmod : (idx : ℤ) ≡ i [ZMOD (T.arcCount : ℤ)] := by
      have hm' : 1 ≤ T.arcCount := by omega
      have heq_r : idx = (modFin hm' i).1 := by
        simp only [idx, modFin_val, hpT_len]
      rw [heq_r]; exact modFin_modEq hm' i
    simpa only [seqWindow_apply, Fin.val_mk, Nat.cast_zero, add_zero] using
      congrFun (seqWindow_eq_of_modEq hS.periodic (n - 1) hmod) ⟨0, by omega⟩
  right_inv := by
    rintro ⟨⟨v₀, p⟩, hp⟩
    have hm : 1 ≤ p.arrows.length := by
      rw [TauCeti.ArrowWalk.length_arrows, hp.length_eq_arcCount]; omega
    have hEq : edgeSubgraph n (seqOfClosedWalk hn p hm) = T :=
      edgeSubgraph_seqOfClosedWalk_eq hn hT p hm hp
    exact Subtype.ext (windowClosedWalk_seqOfClosedWalk_eq (hm := hm) (hEq := hEq) hn hT p hp)

end SequenceCircuitBijection

/-! ### 2. De Bruijn Sequences and Eulerian Circuits in $B_k(n - 1)$ -/

section DeBruijnCorrespondence

/-- The order-`d` `k`-ary de Bruijn digraph `zmodDeBruijnDigraph k d` is strongly connected for all
`k` and `d`. -/
theorem isStronglyConnected_zmodDeBruijnDigraph (k d : ℕ) :
    (zmodDeBruijnDigraph k d).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro x y
  let w (t : ℕ) (ht : t ≤ d) : Fin d → ZMod k :=
    fun j ↦ if hj : j.1 + t < d then x ⟨j.1 + t, hj⟩ else y ⟨j.1 + t - d, by omega⟩
  have hw0 : w 0 (Nat.zero_le d) = x := by ext j; simp only [w, add_zero, j.2, ↓reduceDIte]
  have hwd : w d le_rfl = y := by
    ext j; have hnot : ¬ j.1 + d < d := by omega
    simp only [w, hnot, ↓reduceDIte, Nat.add_sub_cancel]
  suffices hstep : ∀ (t : ℕ) (ht : t ≤ d),
      ReflTransGen (zmodDeBruijnDigraph k d).Adj (w 0 (Nat.zero_le d)) (w t ht) by
    simpa only [hw0, hwd] using hstep d le_rfl
  intro t; induction t with
  | zero => intro _; exact .refl
  | succ t ih =>
    intro ht
    refine (ih (by omega)).tail ((zmodDeBruijnDigraph_adj k d _ _).mpr fun i hi ↦ ?_)
    dsimp only [w]
    have hiff : i + (t + 1) < d ↔ i + 1 + t < d := by omega
    by_cases hlt : i + 1 + t < d
    · have hlt' : i + (t + 1) < d := hiff.mpr hlt
      simp only [hlt, hlt', ↓reduceDIte]; congr 1; ext; dsimp; omega
    · have hlt' : ¬ i + (t + 1) < d := mt hiff.mp hlt
      simp only [hlt, hlt', ↓reduceDIte]; congr 1; ext; dsimp; omega

/-- For `[NeZero k]`, `zmodDeBruijnDigraph k d` is degree-balanced for every order `d`. -/
theorem isBalanced_zmodDeBruijnDigraph (k d : ℕ) [NeZero k] :
    (zmodDeBruijnDigraph k d).IsBalanced := by
  rcases d with _ | d'
  · refine Digraph.IsSymmetric.isBalanced fun u v _ ↦ ?_
    rw [Subsingleton.elim u v]; exact (zmodDeBruijnDigraph_adj k 0 v v).mpr fun _ hi ↦ by omega
  · intro v
    rw [inDegree_zmodDeBruijnDigraph (Nat.succ_pos d'),
      outDegree_zmodDeBruijnDigraph (Nat.succ_pos d')]

/-- `zmodDeBruijnDigraph k d` is active-connected for all `k` and `d`. -/
theorem isActiveConnected_zmodDeBruijnDigraph (k d : ℕ) :
    IsActiveConnected (zmodDeBruijnDigraph k d) := by
  refine isActiveConnected_of_isStronglyConnected (isStronglyConnected_zmodDeBruijnDigraph k d)
    fun v ↦ ?_
  let w : Fin d → ZMod k := fun i ↦ if hi : i.1 + 1 < d then v ⟨i.1 + 1, hi⟩ else 0
  refine Digraph.IsActive.of_adj_left (w := w)
    ((zmodDeBruijnDigraph_adj k d v w).mpr fun i hi ↦ ?_)
  simp only [w, hi, ↓reduceDIte]

/-- For `[NeZero k]`, `zmodDeBruijnDigraph k d` is an Eulerian digraph for every order `d`. -/
theorem isEulerianDigraph_zmodDeBruijnDigraph (k d : ℕ) [NeZero k] :
    IsEulerianDigraph (zmodDeBruijnDigraph k d) :=
  isEulerianDigraph_iff.mpr
    ⟨isActiveConnected_zmodDeBruijnDigraph k d, isBalanced_zmodDeBruijnDigraph k d⟩

/-- Subgraph characterization of `k`-ary de Bruijn sequences of order `n`: `S` is a de Bruijn
sequence of order `n` if and only if `S` is an `n`-window sequence of period `k ^ n` whose
edge-subgraph is the full de Bruijn digraph `zmodDeBruijnDigraph k (n - 1)`. -/
theorem isDeBruijnSequence_iff_isWindowSequence_and_edgeSubgraph_eq {k n : ℕ} {S : ℤ → ZMod k} :
    IsDeBruijnSequence k n S ↔
      IsWindowSequence k n (k ^ n) S ∧ edgeSubgraph n S = zmodDeBruijnDigraph k (n - 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ isDeBruijnSequence_iff_isWindowSequence.mpr h.1⟩
  obtain ⟨hwin, hall⟩ := isDeBruijnSequence_iff.mp h
  refine ⟨hwin, ?_⟩
  rw [edgeSubgraph_def, show (fun u ↦ ∃ i : ℤ, seqWindow n S i = u) = fun _ ↦ True from
    funext fun u ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hall u⟩,
    wordSubdigraph_true_eq hwin.two_le_n]

/-- Period-free subgraph characterization of `k`-ary de Bruijn sequences of order `n`: `S` is a de
Bruijn sequence of order `n` if and only if `S` is an `n`-window sequence (of some period `m`) and
`edgeSubgraph n S = zmodDeBruijnDigraph k (n - 1)`. -/
theorem isDeBruijnSequence_iff_exists_isWindowSequence_and_edgeSubgraph_eq {k n : ℕ}
    {S : ℤ → ZMod k} :
    IsDeBruijnSequence k n S ↔
      (∃ m : ℕ, IsWindowSequence k n m S) ∧ edgeSubgraph n S = zmodDeBruijnDigraph k (n - 1) := by
  constructor
  · intro h
    obtain ⟨hwin, hEq⟩ := isDeBruijnSequence_iff_isWindowSequence_and_edgeSubgraph_eq.mp h
    exact ⟨⟨k ^ n, hwin⟩, hEq⟩
  · rintro ⟨⟨m, hwin⟩, hEq⟩
    have : NeZero k := hwin.neZero_k
    have hn : 2 ≤ n := hwin.two_le_n
    have hm : m = k ^ n := by
      calc m = (edgeSubgraph n S).arcCount := hwin.arcCount_edgeSubgraph.symm
        _ = (zmodDeBruijnDigraph k (n - 1)).arcCount := by rw [hEq]
        _ = k ^ (n - 1 + 1) := arcCount_zmodDeBruijnDigraph (by omega)
        _ = k ^ n := by rw [show n - 1 + 1 = n by omega]
    subst hm; exact isDeBruijnSequence_iff_isWindowSequence.mpr hwin

/-- Canonical bijection between `k`-ary de Bruijn sequences of order `n` and closed directed
Eulerian circuits in `zmodDeBruijnDigraph k (n - 1)` (`2 ≤ k`, `2 ≤ n`). -/
noncomputable def deBruijnSequenceEulerianCircuitEquiv {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 2 ≤ n) :
    {S : ℤ → ZMod k // IsDeBruijnSequence k n S} ≃
      {c : Σ v₀ : Fin (n - 1) → ZMod k,
          TauCeti.ArrowWalk (zmodDeBruijnDigraph k (n - 1)).AdjHom v₀ v₀ //
        (zmodDeBruijnDigraph k (n - 1)).IsEulerianTrail c.2} := by
  have harc : (zmodDeBruijnDigraph k (n - 1)).arcCount = k ^ n := by
    simpa only [show n - 1 + 1 = n by omega] using
      arcCount_zmodDeBruijnDigraph (k := k) (d := n - 1) (by omega)
  have hpos : 0 < (zmodDeBruijnDigraph k (n - 1)).arcCount :=
    (isEulerianDigraph_zmodDeBruijnDigraph k (n - 1)).arcCount_pos
  exact (Equiv.subtypeEquivRight fun S ↦ by
      rw [isDeBruijnSequence_iff_isWindowSequence_and_edgeSubgraph_eq, harc]).trans
    (windowSequenceEulerianCircuitEquiv hk hn le_rfl hpos)

/-- Unconditional existence of a `k`-ary de Bruijn sequence of order `n` for all `2 ≤ k` and
`2 ≤ n`. -/
theorem exists_isDeBruijnSequence {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ S : ℤ → ZMod k, IsDeBruijnSequence k n S := by
  have : NeZero k := ⟨by omega⟩
  have harc : (zmodDeBruijnDigraph k (n - 1)).arcCount = k ^ n := by
    simpa only [show n - 1 + 1 = n by omega] using
      arcCount_zmodDeBruijnDigraph (k := k) (d := n - 1) (by omega)
  obtain ⟨S, hwin, -⟩ :=
    exists_isWindowSequence_of_le_zmodDeBruijnDigraph_of_isEulerianDigraph
      hk hn le_rfl (isEulerianDigraph_zmodDeBruijnDigraph k (n - 1)) harc
  exact ⟨S, isDeBruijnSequence_iff_isWindowSequence.mpr hwin⟩

end DeBruijnCorrespondence

/-! ### 3. Antisymmetric Subgraphs and the Orientable Sequence Correspondence -/

section OrientableCorrespondence

/-- A `k`-ary periodic `n`-window sequence `S` of period `m` is an orientable sequence of order `n`
if and only if its edge-subgraph `edgeSubgraph n S` is antisymmetric in
`zmodDeBruijnDigraph k (n - 1)`. -/
theorem isOrientableSequence_iff_isAntisymmetricSubgraph {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) :
    IsOrientableSequence k n m S ↔ IsAntisymmetricSubgraph k (n - 1) (edgeSubgraph n S) := by
  rw [isOrientableSequence_iff, edgeSubgraph_def,
    isAntisymmetricSubgraph_wordSubdigraph_iff hS.two_le_k hS.two_le_n]
  constructor
  · rintro ⟨-, hor⟩ _ ⟨i, rfl⟩ ⟨j, hj⟩; exact hor j i hj
  · exact fun hanti ↦ ⟨hS, fun i j hij ↦ hanti (seqWindow n S j) ⟨j, rfl⟩ ⟨i, hij⟩⟩

/-- Forward direction of the orientable sequence correspondence: if `S` is a `k`-ary orientable
sequence of order `n` and period `m`, then `edgeSubgraph n S` is an antisymmetric Eulerian
subdigraph of `B_k(n - 1)` containing `m` arcs. -/
theorem IsOrientableSequence.edgeSubgraph_correspondence {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) :
    IsAntisymmetricSubgraph k (n - 1) (edgeSubgraph n S) ∧
      IsEulerianDigraph (edgeSubgraph n S) ∧
      (edgeSubgraph n S).arcCount = m :=
  ⟨(isOrientableSequence_iff_isAntisymmetricSubgraph hS.isWindowSequence).mp hS,
    isEulerianDigraph_edgeSubgraph_of_isWindowSequence hS.isWindowSequence,
    hS.isWindowSequence.arcCount_edgeSubgraph⟩

/-- Converse direction of the orientable sequence correspondence: if `T` is an antisymmetric
Eulerian subdigraph of `B_k(n - 1)` containing `m` arcs, then there exists a `k`-ary orientable
sequence `S` of order `n` and period `m` whose edge-subgraph is `T`. -/
theorem exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph
    {k n m : ℕ} [NeZero k] {T : Digraph (Fin (n - 1) → ZMod k)}
    (hanti : IsAntisymmetricSubgraph k (n - 1) T) (hEul : IsEulerianDigraph T)
    (harc : T.arcCount = m) :
    ∃ S : ℤ → ZMod k, IsOrientableSequence k n m S ∧ edgeSubgraph n S = T := by
  obtain ⟨hk, hd, hT, -⟩ := isAntisymmetricSubgraph_iff.mp hanti
  obtain ⟨S, hwin, hEq⟩ :=
    exists_isWindowSequence_of_le_zmodDeBruijnDigraph_of_isEulerianDigraph
      hk (by omega) hT hEul harc
  exact ⟨S, (isOrientableSequence_iff_isAntisymmetricSubgraph hwin).mpr (hEq ▸ hanti), hEq⟩

/-- Combined correspondence between `k`-ary orientable sequences of order `n` and period `m` and
antisymmetric Eulerian subdigraphs of `B_k(n - 1)` with `m` arcs: `T` is the edge-subgraph of some
orientable sequence of order `n` and period `m` if and only if `T` is antisymmetric in
`B_k(n - 1)`, Eulerian, and has `m` arcs. -/
theorem orientableSequence_correspondence {k n m : ℕ} [NeZero k]
    (T : Digraph (Fin (n - 1) → ZMod k)) :
    (∃ S : ℤ → ZMod k, IsOrientableSequence k n m S ∧ edgeSubgraph n S = T) ↔
      IsAntisymmetricSubgraph k (n - 1) T ∧ IsEulerianDigraph T ∧ T.arcCount = m :=
  ⟨fun ⟨_, hS, hEq⟩ ↦ hEq ▸ hS.edgeSubgraph_correspondence, fun ⟨hanti, hEul, harc⟩ ↦
    exists_isOrientableSequence_of_isAntisymmetricSubgraph_of_isEulerianDigraph hanti hEul harc⟩

/-- Canonical bijection between `k`-ary orientable sequences `S` of order `n` with
`edgeSubgraph n S = T` and closed directed Eulerian circuits in an antisymmetric Eulerian
subdigraph `T` of `B_k(n - 1)`, showing that distinct Eulerian circuits in `T` correspond to
distinct orientable sequences with edge-subgraph `T`. -/
noncomputable def orientableSequenceEulerianCircuitEquiv {k n : ℕ} [NeZero k]
    {T : Digraph (Fin (n - 1) → ZMod k)} (hanti : IsAntisymmetricSubgraph k (n - 1) T)
    (hEul : IsEulerianDigraph T) :
    {S : ℤ → ZMod k // IsOrientableSequence k n T.arcCount S ∧ edgeSubgraph n S = T} ≃
      {c : Σ v₀ : Fin (n - 1) → ZMod k, TauCeti.ArrowWalk T.AdjHom v₀ v₀ //
        T.IsEulerianTrail c.2} := by
  obtain ⟨hk, hd, hT, -⟩ := isAntisymmetricSubgraph_iff.mp hanti
  exact (Equiv.subtypeEquivRight fun S ↦ by
      refine and_congr_left fun hEq ↦ ?_
      exact ⟨IsOrientableSequence.isWindowSequence, fun hwin ↦
        (isOrientableSequence_iff_isAntisymmetricSubgraph hwin).mpr (hEq ▸ hanti)⟩).trans
    (windowSequenceEulerianCircuitEquiv hk (by omega) hT hEul.arcCount_pos)

@[simp] theorem seqWindow_shift {α : Type*} (n : ℕ) (S : ℤ → α) (c i : ℤ) :
    seqWindow n (fun t ↦ S (t + c)) i = seqWindow n S (i + c) := by
  ext j; simp only [seqWindow_apply]; congr 1; ring

/-- Shifting a bi-infinite sequence by any integer offset leaves `edgeSubgraph n` unchanged. -/
@[simp] theorem edgeSubgraph_shift {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) (c : ℤ) :
    edgeSubgraph n (fun i ↦ S (i + c)) = edgeSubgraph n S := by
  ext x y; simp only [edgeSubgraph_adj, seqWindow_shift]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hx, hy⟩ ↦ ⟨_, ⟨i + c, rfl⟩, hx, hy⟩,
    fun ⟨_, ⟨i, rfl⟩, hx, hy⟩ ↦ ⟨_, ⟨i - c, by rw [sub_add_cancel]⟩, hx, hy⟩⟩

/-- Shifting an `n`-window sequence by `c : ℤ` preserves `IsWindowSequence k n m`. -/
theorem IsWindowSequence.shift {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) (c : ℤ) :
    IsWindowSequence k n m (fun i ↦ S (i + c)) := by
  refine isWindowSequence_iff.mpr
    ⟨hS.two_le_k, hS.two_le_n, hS.one_le_m, fun i ↦ ?_, fun i j h ↦ ?_⟩
  · simpa only [show i + (m : ℤ) + c = i + c + (m : ℤ) by ring] using hS.periodic (i + c)
  · simp only [seqWindow_shift] at h
    exact Int.ModEq.add_right_cancel' c (hS.modEq_of_seqWindow_eq h)

/-- Shifting an orientable sequence by `c : ℤ` preserves `IsOrientableSequence k n m`. -/
theorem IsOrientableSequence.shift {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (c : ℤ) :
    IsOrientableSequence k n m (fun i ↦ S (i + c)) := by
  refine isOrientableSequence_iff.mpr ⟨hS.isWindowSequence.shift c, fun i j hij ↦ ?_⟩
  simp only [seqWindow_shift] at hij
  exact hS.seqWindow_ne_reverseWord (i + c) (j + c) hij

end OrientableCorrespondence

/-! ### 4. Concrete Non-Vacuity Witnesses over `ZMod 3` -/

section ZMod3Witnesses

/-- Concrete non-vacuity check on `ZMod 3`:
1. the ternary subgraph `T = wordSubdigraph 3 2 (fun u ↦ u 1 - u 0 = 1)` of `B_3(1)` is
   antisymmetric, Eulerian, and has `3` arcs, so `orientableSequence_correspondence` produces an
   order-`2` ternary orientable sequence of period `3` with edge-subgraph `T`, and
   `orientableSequenceEulerianCircuitEquiv` maps `ternaryModSeq` and its shift to two distinct
   closed directed Eulerian circuits in `T`;
2. `B_3(1)` admits an order-`2` ternary de Bruijn sequence of period `9` (corresponding under
   `deBruijnSequenceEulerianCircuitEquiv` to a closed Eulerian circuit of length `9` in `B_3(1)`)
   whose edge-subgraph is Eulerian yet not antisymmetric, so no de Bruijn sequence of order `2`
   over `ZMod 3` is orientable. -/
theorem exists_distinct_orientableSequences_same_edgeSubgraph_zmod3 :
    (let T := wordSubdigraph 3 2 (fun u ↦ u 1 - u 0 = 1);
      (∃ S : ℤ → ZMod 3, IsOrientableSequence 3 2 3 S ∧ edgeSubgraph 2 S = T) ∧
        (∃ c₁ c₂ : {c : Σ v₀ : Fin 1 → ZMod 3, TauCeti.ArrowWalk T.AdjHom v₀ v₀ //
            T.IsEulerianTrail c.2}, c₁ ≠ c₂)) ∧
      (∃ S₁ S₂ : ℤ → ZMod 3,
        S₁ ≠ S₂ ∧ IsOrientableSequence 3 2 3 S₁ ∧ IsOrientableSequence 3 2 3 S₂ ∧
          edgeSubgraph 2 S₁ = edgeSubgraph 2 S₂) ∧
      (∃ S : ℤ → ZMod 3,
        IsDeBruijnSequence 3 2 S ∧ IsEulerianDigraph (edgeSubgraph 2 S) ∧
          ¬ IsOrientableSequence 3 2 9 S ∧
          ∃ c : Σ v₀ : Fin 1 → ZMod 3,
              TauCeti.ArrowWalk (zmodDeBruijnDigraph 3 1).AdjHom v₀ v₀,
            (zmodDeBruijnDigraph 3 1).IsEulerianTrail c.2 ∧ c.2.length = 9) := by
  have heq : edgeSubgraph 2 ternaryModSeq = wordSubdigraph 3 2 (fun u ↦ u 1 - u 0 = 1) := by
    rw [edgeSubgraph_def]; ext x y; simp only [wordSubdigraph_adj]
    refine exists_congr fun u ↦ and_congr_left fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      have h0 : seqWindow 2 ternaryModSeq i 0 = (i : ZMod 3) := by
        simp only [seqWindow_apply, Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero,
          ternaryModSeq_apply]
      have h1 : seqWindow 2 ternaryModSeq i 1 = (i : ZMod 3) + 1 := by
        simp only [seqWindow_apply, Fin.isValue, Fin.val_one, Nat.cast_one, ternaryModSeq_apply,
          Int.cast_add, Int.cast_one]
      rw [h0, h1, add_sub_cancel_left]
    · intro hu; refine ⟨(u 0).val, ?_⟩; ext j; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, seqWindow_apply, Fin.val_zero, Nat.cast_zero,
          add_zero, ternaryModSeq_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
      · simp only [Fin.mk_one, Fin.isValue, seqWindow_apply, Fin.val_one, Nat.cast_one,
          ternaryModSeq_apply, Int.cast_add, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val,
          ← hu, add_sub_cancel]
  have hne : ternaryModSeq ≠ fun i ↦ ternaryModSeq (i + 1) := fun hEq ↦
    absurd (by simpa using congrFun hEq 0 : ternaryModSeq 0 = ternaryModSeq 1) (by decide)
  refine ⟨?_, ⟨ternaryModSeq, fun i ↦ ternaryModSeq (i + 1), hne,
    isOrientableSequence_ternaryModSeq, isOrientableSequence_ternaryModSeq.shift 1,
    (edgeSubgraph_shift 2 ternaryModSeq 1).symm⟩, ?_⟩
  · dsimp only
    have hcorr := isOrientableSequence_ternaryModSeq.edgeSubgraph_correspondence
    rw [heq] at hcorr
    refine ⟨(orientableSequence_correspondence _).mpr hcorr, ?_⟩
    let eqv := orientableSequenceEulerianCircuitEquiv (n := 2) hcorr.1 hcorr.2.1
    let c₁ := eqv ⟨ternaryModSeq, hcorr.2.2.symm ▸ isOrientableSequence_ternaryModSeq, heq⟩
    let c₂ := eqv ⟨fun i ↦ ternaryModSeq (i + 1),
      hcorr.2.2.symm ▸ isOrientableSequence_ternaryModSeq.shift 1,
      (edgeSubgraph_shift 2 ternaryModSeq 1).trans heq⟩
    exact ⟨c₁, c₂, fun hc ↦ hne (congrArg Subtype.val (eqv.injective hc))⟩
  · obtain ⟨S, hS⟩ := exists_isDeBruijnSequence (k := 3) (n := 2) (by decide) (by decide)
    obtain ⟨hwin, hEq⟩ := isDeBruijnSequence_iff_isWindowSequence_and_edgeSubgraph_eq.mp hS
    let c := deBruijnSequenceEulerianCircuitEquiv (k := 3) (n := 2) (by decide) (by decide) ⟨S, hS⟩
    refine ⟨S, hS, isEulerianDigraph_edgeSubgraph_of_isWindowSequence hwin, fun hor ↦ ?_,
      c.1, c.2, ?_⟩
    · have hanti := (isOrientableSequence_iff_isAntisymmetricSubgraph hwin).mp hor
      rw [hEq, ← wordSubdigraph_true_eq (k := 3) (n := 2) (by decide),
        isAntisymmetricSubgraph_wordSubdigraph_iff (by decide) (by decide)] at hanti
      exact hanti 0 trivial trivial
    · rw [c.2.length_eq_arcCount, arcCount_zmodDeBruijnDigraph (by decide)]; rfl

end ZMod3Witnesses

end Papers.arxiv_2507_02526
