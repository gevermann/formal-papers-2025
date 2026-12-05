module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08251.SlabContinuation
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import PaperLib.Topology.Homeomorph.Conjugacy
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Topological Horseshoes and Semi-Conjugacy to the Full Shift

This module formalizes multi-step finite-word orbit realization via Brouwer's fixed-point theorem,
forward, backward, two-sided, and bi-infinite itinerary cylinders, and the topological horseshoe
semi-conjugacy to the full shift on $N$ symbols from Jizhou Li, Keisuke Fujioka, and Akira Shudo,
*Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps*
(`arXiv:2509.08251v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.IsUpperHorizontalSlab`: upper-hemicontinuous horizontal slab
  predicate symmetric to `IsUpperVerticalSlab`.
* `Papers.arxiv_2509_08251.exists_orbit_of_word`: multi-step Brouwer fixed-point realization of
  any finite symbol word $w : \mathrm{Fin}(M + 1) \to \mathrm{Fin}\,N$ with prescribed initial
  vertical coordinate $s_{\mathrm{start}} \in I^s$ and terminal horizontal coordinate
  $u_{\mathrm{end}} \in I^u$.
* `Papers.arxiv_2509_08251.forwardCylinder`,
  `Papers.arxiv_2509_08251.forwardCylinder_isUpperVerticalSlab`,
  `Papers.arxiv_2509_08251.backwardCylinder`,
  `Papers.arxiv_2509_08251.backwardCylinder_isUpperHorizontalSlab`,
  `Papers.arxiv_2509_08251.twoSidedCylinder`,
  `Papers.arxiv_2509_08251.itineraryFiber`,
  `Papers.arxiv_2509_08251.cylinder_nonempty`: forward cylinders $V_{i_0,\dots,i_k}$, backward
  cylinders $H_{i_{-1},\dots,i_{-k}}$, nested finite cylinders $\Lambda_k(\omega)$, and nonempty
  compact bi-infinite itinerary fibers $\Lambda_\omega$.
* `Papers.arxiv_2509_08251.horseshoeInvariantSet`,
  `Papers.arxiv_2509_08251.horseshoeInvariantSet_eq_maximalInvariant`,
  `Papers.arxiv_2509_08251.exists_disjoint_horizontalSlabs`,
  `Papers.arxiv_2509_08251.exists_disjoint_horizontalSlabs_of_split`,
  `Papers.arxiv_2509_08251.exists_invariant_semiconj_fullShift`,
  `Papers.arxiv_2509_08251.exists_invariant_semiconj_fullShift_of_split`: decomposition of
  $f(R) \cap R$ into $N$ pairwise disjoint horizontal slabs, identification of $\Lambda$ with the
  maximal invariant set $\bigcap_{k \in \mathbb{Z}} f^k(R)$, and existence of a nonempty compact
  $f$-invariant subset $\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f^k(R)$ on which $f|_\Lambda$
  is topologically semi-conjugate to the full two-sided shift on $N$ symbols.

## Source correspondence

* Semi-conjugacy to the full shift on $N$ symbols, forward/backward slab intersections, Cantor
  intersection of $\Lambda_k$, and
  continuity/equivariance of the itinerary map $\pi : \Lambda \to \Sigma_N$:
  `Paperfolding.tex:186-270`.
-/

public section

namespace Papers.arxiv_2509_08251

open Function Metric Set Topology

/-! ### Homeomorphism Integer-Iterate Helpers -/

section HomeomorphZPowHelpers

private theorem homeomorph_one_apply {X : Type*} [TopologicalSpace X] (x : X) :
    (1 : X ≃ₜ X) x = x := rfl

private theorem homeomorph_zpow_add_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (m n : ℤ) (x : X) : (f ^ (m + n)) x = (f ^ m) ((f ^ n) x) := by
  rw [zpow_add]; rfl

private theorem homeomorph_zpow_neg_cancel {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℤ) (x : X) : (f ^ n) ((f ^ (-n)) x) = x := by
  rw [← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, homeomorph_one_apply]

private theorem homeomorph_zpow_neg_cancel_left {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℤ) (x : X) : (f ^ (-n)) ((f ^ n) x) = x := by
  rw [← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, homeomorph_one_apply]

private theorem homeomorph_zpow_nat {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (j : ℕ) (x : X) : (f ^ (j : ℤ)) x = (f : X → X)^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [add_comm, homeomorph_zpow_add_apply, zpow_one, ih, Function.iterate_succ_apply']

end HomeomorphZPowHelpers

/-! ### Upper-Hemicontinuous Horizontal Slabs -/

section UpperHorizontalSlab

/-- A subset $H \subseteq R = I^u \times I^s$ is an upper-semicontinuous horizontal slab of $R$ if
there exists an upper-hemicontinuous set-valued map $\Psi : I^u \to \mathcal{C}(I^s)$ into nonempty
closed subsets of $I^s$ whose fiberwise graph is $H$. -/
def IsUpperHorizontalSlab {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s)))
    (H : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))) : Prop :=
  ∃ Ψ : I_u → Set (EuclideanSpace ℝ (Fin n_s)),
    (∀ u : I_u, (Ψ u).Nonempty ∧ IsClosed ((Subtype.val : I_s → _) ⁻¹' Ψ u) ∧ Ψ u ⊆ I_s) ∧
    UpperHemicontinuous (fun u : I_u ↦ (Subtype.val : I_s → _) ⁻¹' Ψ u) ∧
    H = {p ∈ hypercylinder I_u I_s | ∃ hu : p.1 ∈ I_u, p.2 ∈ Ψ ⟨p.1, hu⟩}

variable {n_u n_s : ℕ}
  {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
  {I_s : Set (EuclideanSpace ℝ (Fin n_s))}

@[simp, grind =]
theorem isUpperHorizontalSlab_iff
    {H : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))} :
    IsUpperHorizontalSlab I_u I_s H ↔
      ∃ Ψ : I_u → Set (EuclideanSpace ℝ (Fin n_s)),
        (∀ u : I_u, (Ψ u).Nonempty ∧ IsClosed ((Subtype.val : I_s → _) ⁻¹' Ψ u) ∧ Ψ u ⊆ I_s) ∧
        UpperHemicontinuous (fun u : I_u ↦ (Subtype.val : I_s → _) ⁻¹' Ψ u) ∧
        H = {p ∈ hypercylinder I_u I_s | ∃ hu : p.1 ∈ I_u, p.2 ∈ Ψ ⟨p.1, hu⟩} := by rfl

private theorem isUpperHorizontalSlab_of_isClosed_in_hypercylinder
    {H : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    (hIs : IsCompact I_s) (hHR : H ⊆ hypercylinder I_u I_s)
    (hclosed : IsClosed ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹' H))
    (hne : ∀ u : I_u, ∃ s ∈ I_s, (u.1, s) ∈ H) :
    IsUpperHorizontalSlab I_u I_s H := by
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs
  let Ψ : I_u → Set (EuclideanSpace ℝ (Fin n_s)) := fun u ↦ {s ∈ I_s | (u.1, s) ∈ H}
  let F : I_u → Set I_s := fun u ↦ (Subtype.val : I_s → _) ⁻¹' Ψ u
  let incl : I_u × I_s → hypercylinder I_u I_s :=
    fun q ↦ ⟨(q.1.1, q.2.1), mem_hypercylinder_iff.mpr ⟨q.1.2, q.2.2⟩⟩
  have hincl_cont : Continuous incl :=
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hG_closed : IsClosed {q : I_u × I_s | q.2 ∈ F q.1} := by
    have heq : {q : I_u × I_s | q.2 ∈ F q.1} = incl ⁻¹' (Subtype.val ⁻¹' H) := by
      ext ⟨u, s⟩; simp [F, Ψ, incl]
    rw [heq]; exact hclosed.preimage hincl_cont
  rw [isUpperHorizontalSlab_iff]
  refine ⟨Ψ, fun u ↦ ?_, ?_, ?_⟩
  · obtain ⟨s, hsI, hsH⟩ := hne u
    exact ⟨⟨s, hsI, hsH⟩, hG_closed.preimage (continuous_const.prodMk continuous_id),
      fun _ h ↦ h.1⟩
  · rw [upperHemicontinuous_iff]
    intro u t ht
    obtain ⟨U, hU_open, hFuU, hUt⟩ := mem_nhdsSet_iff_exists.mp ht
    let K : Set I_s := Uᶜ
    have hsub : ({u} : Set I_u) ×ˢ K ⊆ {q : I_u × I_s | q.2 ∈ F q.1}ᶜ := by
      rintro ⟨u', s⟩ ⟨rfl, hsK⟩ hsF; exact hsK (hFuU hsF)
    obtain ⟨O_u, O_s, hOu_open, -, huOu, hKOs, hprod⟩ := generalized_tube_lemma
      isCompact_singleton hU_open.isClosed_compl.isCompact hG_closed.isOpen_compl hsub
    filter_upwards [hOu_open.mem_nhds (singleton_subset_iff.mp huOu)] with u' hu'
    refine mem_nhdsSet_iff_exists.mpr ⟨U, hU_open, ?_, hUt⟩
    intro s hsF; by_contra hs_not
    exact hprod (mk_mem_prod hu' (hKOs hs_not)) (hsF : (u', s) ∈ {q : I_u × I_s | q.2 ∈ F q.1})
  · ext ⟨u, s⟩
    simp only [Ψ, mem_ofPred_eq, mem_hypercylinder_iff]
    exact ⟨fun hh ↦ ⟨mem_hypercylinder_iff.mp (hHR hh), (mem_hypercylinder_iff.mp (hHR hh)).1,
      (mem_hypercylinder_iff.mp (hHR hh)).2, hh⟩, fun ⟨_, _, _, hh⟩ ↦ hh⟩

end UpperHorizontalSlab

/-! ### Multi-Step Brouwer Word Realization and Cylinder Sets -/

section CylindersAndWordRealization

variable {n_u n_s N : ℕ}
  {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
  {I_s : Set (EuclideanSpace ℝ (Fin n_s))}

/-- Multi-step Brouwer fixed-point word realization: for any finite word
$w : \mathrm{Fin}(M + 1) \to \mathrm{Fin}\,N$, initial vertical coordinate $s_{\mathrm{start}} \in
I^s$, and terminal horizontal coordinate $u_{\mathrm{end}} \in I^u$, there exists $u_0 \in I^u$
such that for every $0 \le r \le M$, $f^r(u_0, s_{\mathrm{start}}) \in V_{w(r)}$ and
$f^{r+1}(u_0, s_{\mathrm{start}}) \in H_{w(r)}$, with
$(f^{M+1}(u_0, s_{\mathrm{start}}))_u = u_{\mathrm{end}}$. -/
theorem exists_orbit_of_word
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    {M : ℕ} (w : Fin (M + 1) → Fin N) (s_start : I_s) (u_end : I_u) :
    ∃ u₀ : I_u,
      (∀ r : Fin (M + 1),
        (f : _ → _)^[r.1] (u₀.1, s_start.1) ∈ verticalSlabOfContinuation f (ψ (w r))) ∧
      (∀ r : Fin (M + 1),
        (f : _ → _)^[r.1 + 1] (u₀.1, s_start.1) ∈ horizontalSlabOfContinuation (ψ (w r))) ∧
      ((f : _ → _)^[M + 1] (u₀.1, s_start.1)).1 = u_end.1 := by
  obtain ⟨e_u⟩ := isTopologicalDisk_iff.mp hIu
  obtain ⟨e_s⟩ := isTopologicalDisk_iff.mp hIs
  let E_u := EuclideanSpace ℝ (Fin n_u)
  let E_s := EuclideanSpace ℝ (Fin n_s)
  let Amb := (Fin (M + 1) → E_u) × (Fin (M + 1) → E_s)
  let C : Set Amb :=
    (Set.univ.pi fun _ : Fin (M + 1) ↦ closedBall (0 : E_u) 1) ×ˢ
      (Set.univ.pi fun _ : Fin (M + 1) ↦ closedBall (0 : E_s) 1)
  have hC_comp : IsCompact C :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  have hC_conv : Convex ℝ C :=
    (convex_pi (s := Set.univ) fun _ _ ↦ convex_closedBall (0 : E_u) 1).prod
      (convex_pi (s := Set.univ) fun _ _ ↦ convex_closedBall (0 : E_s) 1)
  have hC_ne : C.Nonempty := ⟨(0, 0), mem_univ_pi.mpr fun _ ↦ mem_closedBall_self zero_le_one,
    mem_univ_pi.mpr fun _ ↦ mem_closedBall_self zero_le_one⟩
  let Dom := (Fin (M + 1) → I_u) × (Fin (M + 1) → I_s)
  let toC : Dom → C := fun us ↦
    ⟨(fun r ↦ (e_u (us.1 r)).1, fun r ↦ (e_s (us.2 r)).1),
      ⟨mem_univ_pi.mpr fun r ↦ (e_u (us.1 r)).2, mem_univ_pi.mpr fun r ↦ (e_s (us.2 r)).2⟩⟩
  let fromC : C → Dom := fun c ↦
    (fun r ↦ e_u.symm ⟨c.1.1 r, c.2.1 r trivial⟩, fun r ↦ e_s.symm ⟨c.1.2 r, c.2.2 r trivial⟩)
  have htoC_cont : Continuous toC :=
    ((continuous_pi fun r ↦ continuous_subtype_val.comp
        (e_u.continuous.comp ((continuous_apply r).comp continuous_fst))).prodMk
      (continuous_pi fun r ↦ continuous_subtype_val.comp
        (e_s.continuous.comp ((continuous_apply r).comp continuous_snd)))).subtype_mk _
  have hfromC_cont : Continuous fromC :=
    (continuous_pi fun r ↦ e_u.symm.continuous.comp
      (((continuous_apply r).comp
        (continuous_fst.comp continuous_subtype_val)).subtype_mk _)).prodMk
    (continuous_pi fun r ↦ e_s.symm.continuous.comp
      (((continuous_apply r).comp
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
  have hleft (us : Dom) : fromC (toC us) = us :=
    Prod.ext (funext fun r ↦ e_u.symm_apply_apply (us.1 r))
      (funext fun r ↦ e_s.symm_apply_apply (us.2 r))
  let T_u : Dom → (Fin (M + 1) → I_u) := fun us r ↦
    if hr : r.1 + 1 < M + 1 then φ (w r) (us.1 ⟨r.1 + 1, hr⟩, us.2 r)
    else φ (w r) (u_end, us.2 r)
  let T_s : Dom → (Fin (M + 1) → I_s) := fun us r ↦
    if hr : r.1 = 0 then s_start
    else ψ (w ⟨r.1 - 1, by omega⟩) (us.1 r, us.2 ⟨r.1 - 1, by omega⟩)
  have hTu_cont : Continuous T_u := continuous_pi fun r ↦ by
    by_cases hr : r.1 + 1 < M + 1
    · simp only [T_u, dite_eq_left hr]
      exact (φ (w r)).continuous.comp
        (((continuous_apply (⟨r.1 + 1, hr⟩ : Fin (M + 1))).comp continuous_fst).prodMk
          ((continuous_apply r).comp continuous_snd))
    · simp only [T_u, dite_eq_right hr]
      exact (φ (w r)).continuous.comp
        (continuous_const.prodMk ((continuous_apply r).comp continuous_snd))
  have hTs_cont : Continuous T_s := continuous_pi fun r ↦ by
    by_cases hr : r.1 = 0
    · simp only [T_s, dite_eq_left hr]; exact continuous_const
    · simp only [T_s, dite_eq_right hr]
      exact (ψ (w ⟨r.1 - 1, by omega⟩)).continuous.comp
        (((continuous_apply r).comp continuous_fst).prodMk
          ((continuous_apply (⟨r.1 - 1, by omega⟩ : Fin (M + 1))).comp continuous_snd))
  let T : Dom → Dom := fun us ↦ (T_u us, T_s us)
  let G : C(C, C) :=
    ⟨toC ∘ T ∘ fromC, htoC_cont.comp ((hTu_cont.prodMk hTs_cont).comp hfromC_cont)⟩
  obtain ⟨c₀, hc₀⟩ := TauCeti.brouwerFixedPoint_compactConvex hC_comp hC_conv hC_ne G
  let us : Dom := fromC c₀
  have hfix : T us = us := by
    calc T us = fromC (toC (T (fromC c₀))) := (hleft _).symm
      _ = fromC (G c₀) := rfl
      _ = us := congr_arg fromC hc₀
  have hu_eq (r : Fin (M + 1)) : us.1 r = T_u us r :=
    (congr_fun (congr_arg Prod.fst hfix) r).symm
  have hs_eq (r : Fin (M + 1)) : us.2 r = T_s us r :=
    (congr_fun (congr_arg Prod.snd hfix) r).symm
  let u₀ : I_u := us.1 0
  have hs0 : us.2 0 = s_start := by
    rw [hs_eq]; simp [T_s]
  have hit (k : ℕ) (hk : k < M + 1) :
      (f : _ → _)^[k] (u₀.1, s_start.1) = ((us.1 ⟨k, hk⟩).1, (us.2 ⟨k, hk⟩).1) := by
    induction k with
    | zero =>
      have hfin0 : (⟨0, hk⟩ : Fin (M + 1)) = 0 := rfl
      rw [hfin0, hs0]; rfl
    | succ k ih =>
      have hk0 : k < M + 1 := Nat.lt_of_succ_lt hk
      rw [Function.iterate_succ_apply', ih hk0]
      have hu_k : us.1 ⟨k, hk0⟩ = φ (w ⟨k, hk0⟩) (us.1 ⟨k + 1, hk⟩, us.2 ⟨k, hk0⟩) := by
        rw [hu_eq ⟨k, hk0⟩]; dsimp only [T_u]; rw [dite_eq_left hk]
      have hs_k1 : us.2 ⟨k + 1, hk⟩ = ψ (w ⟨k, hk0⟩) (us.1 ⟨k + 1, hk⟩, us.2 ⟨k, hk0⟩) := by
        rw [hs_eq ⟨k + 1, hk⟩]; simp [T_s]
      rw [hu_k, hφψ (w ⟨k, hk0⟩) (us.1 ⟨k + 1, hk⟩) (us.2 ⟨k, hk0⟩), hs_k1]
  have hmem_V (r : Fin (M + 1)) :
      ((us.1 r).1, (us.2 r).1) ∈ verticalSlabOfContinuation f (ψ (w r)) := by
    rw [verticalSlabOfContinuation_eq_range f (hφψ (w r))]
    by_cases hr : r.1 + 1 < M + 1
    · refine ⟨(us.1 ⟨r.1 + 1, hr⟩, us.2 r), Prod.ext ?_ rfl⟩
      have h := hu_eq r; simp only [T_u, dite_eq_left hr] at h; exact congr_arg Subtype.val h.symm
    · refine ⟨(u_end, us.2 r), Prod.ext ?_ rfl⟩
      have h := hu_eq r; simp only [T_u, dite_eq_right hr] at h; exact congr_arg Subtype.val h.symm
  refine ⟨u₀, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · rw [hit r.1 r.2]; exact hmem_V r
  · rw [Function.iterate_succ_apply', hit r.1 r.2]
    exact mem_verticalSlabOfContinuation_iff.mp (hmem_V r)
  · rw [Function.iterate_succ_apply', hit M (Nat.lt_succ_self M)]
    let rM : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
    have hrM : ¬ (rM.1 + 1 < M + 1) := by simp [rM]
    have huM : us.1 rM = φ (w rM) (u_end, us.2 rM) := by
      have h := hu_eq rM; simp only [T_u, dite_eq_right hrM] at h; exact h
    change (f ((us.1 rM).1, (us.2 rM).1)).1 = u_end.1
    rw [huM, hφψ (w rM) u_end (us.2 rM)]

/-- Forward cylinder $V_{w_0, \dots, w_k} = \bigcap_{m=0}^k f^{-m}(V_{w_m})$. -/
def forwardCylinder
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) {k : ℕ} (w : Fin (k + 1) → Fin N) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  ⋂ m : Fin (k + 1), (f^[m.1]) ⁻¹' verticalSlabOfContinuation f (ψ (w m))

theorem forwardCylinder_def
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) {k : ℕ} (w : Fin (k + 1) → Fin N) :
    forwardCylinder f ψ w =
      ⋂ m : Fin (k + 1), (f^[m.1]) ⁻¹' verticalSlabOfContinuation f (ψ (w m)) := by rfl

@[simp, grind =]
theorem mem_forwardCylinder_iff
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {ψ : Fin N → C(I_u × I_s, I_s)} {k : ℕ} {w : Fin (k + 1) → Fin N}
    {q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    q ∈ forwardCylinder f ψ w ↔
      ∀ m : Fin (k + 1), f^[m.1] q ∈ verticalSlabOfContinuation f (ψ (w m)) := by
  simp [forwardCylinder_def]

/-- Every forward cylinder lies inside `hypercylinder I_u I_s`. -/
theorem forwardCylinder_subset_hypercylinder
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    {k : ℕ} (w : Fin (k + 1) → Fin N) :
    forwardCylinder f ψ w ⊆ hypercylinder I_u I_s := fun _ hq ↦
  verticalSlabOfContinuation_subset_hypercylinder f (hφψ (w 0))
    ((mem_forwardCylinder_iff.mp hq) 0)

/-- On compact `I_u` and `I_s`, every forward cylinder is compact. -/
theorem isCompact_forwardCylinder (hIu : IsCompact I_u) (hIs : IsCompact I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    {k : ℕ} (w : Fin (k + 1) → Fin N) :
    IsCompact (forwardCylinder f ψ w) := by
  have hR_comp : IsCompact (hypercylinder I_u I_s) := hypercylinder_def I_u I_s ▸ hIu.prod hIs
  have hclosed : IsClosed (forwardCylinder f ψ w) := by
    rw [forwardCylinder_def]
    exact isClosed_iInter fun m ↦
      (isCompact_verticalSlabOfContinuation hIu hIs f (hφψ (w m))).isClosed.preimage
        (f.continuous.iterate m.1)
  exact hR_comp.of_isClosed_subset hclosed (forwardCylinder_subset_hypercylinder f hφψ w)

/-- Every forward cylinder is nonempty and satisfies `IsUpperVerticalSlab I_u I_s`. -/
theorem forwardCylinder_isUpperVerticalSlab
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    {k : ℕ} (w : Fin (k + 1) → Fin N) :
    (forwardCylinder f ψ w).Nonempty ∧
      IsUpperVerticalSlab I_u I_s (forwardCylinder f ψ w) := by
  obtain ⟨u_end_val, hu_end⟩ := hIu.nonempty
  obtain ⟨s₀_val, hs₀⟩ := hIs.nonempty
  let u_end : I_u := ⟨u_end_val, hu_end⟩
  have hcomp := isCompact_forwardCylinder hIu.isCompact hIs.isCompact f hφψ w
  have hne_fiber (s : I_s) : ∃ u ∈ I_u, (u, s.1) ∈ forwardCylinder f ψ w := by
    obtain ⟨u₀, hV, _, _⟩ := exists_orbit_of_word hIu hIs f hφψ w s u_end
    exact ⟨u₀.1, u₀.2, mem_forwardCylinder_iff.mpr hV⟩
  obtain ⟨u₀, _, hu₀_mem⟩ := hne_fiber ⟨s₀_val, hs₀⟩
  exact ⟨⟨(u₀, s₀_val), hu₀_mem⟩, isUpperVerticalSlab_of_isClosed_in_hypercylinder hIu.isCompact
    (forwardCylinder_subset_hypercylinder f hφψ w)
    (hcomp.isClosed.preimage continuous_subtype_val) hne_fiber⟩

/-- Backward cylinder $H_{w_0, \dots, w_{k-1}} = \bigcap_{m=0}^{k-1} f^m(H_{w_m})$ corresponding to
$H_{i_{-1}} \cap f(H_{i_{-2}}) \cap \dots \cap f^{k-1}(H_{i_{-k}})$. -/
def backwardCylinder
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) {k : ℕ} (w : Fin k → Fin N) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  ⋂ m : Fin k, (f^[m.1]) '' horizontalSlabOfContinuation (ψ (w m))

theorem backwardCylinder_def
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) {k : ℕ} (w : Fin k → Fin N) :
    backwardCylinder f ψ w =
      ⋂ m : Fin k, (f^[m.1]) '' horizontalSlabOfContinuation (ψ (w m)) := by rfl

@[simp, grind =]
theorem mem_backwardCylinder_iff
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {ψ : Fin N → C(I_u × I_s, I_s)} {k : ℕ} {w : Fin k → Fin N}
    {q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    q ∈ backwardCylinder f ψ w ↔
      ∀ m : Fin k, q ∈ (f^[m.1]) '' horizontalSlabOfContinuation (ψ (w m)) := by
  simp [backwardCylinder_def]

/-- Every positive-length backward cylinder $H_{w_0, \dots, w_k}$ is compact and nonempty. -/
theorem isCompact_and_nonempty_backwardCylinder
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    {k : ℕ} (w : Fin (k + 1) → Fin N) :
    IsCompact (backwardCylinder f ψ w) ∧ (backwardCylinder f ψ w).Nonempty := by
  have hH0 : IsCompact (horizontalSlabOfContinuation (ψ (w 0))) :=
    isCompact_horizontalSlabOfContinuation hIu.isCompact hIs.isCompact (ψ (w 0))
  have hsub : backwardCylinder f ψ w ⊆ horizontalSlabOfContinuation (ψ (w 0)) := fun q hq ↦ by
    simpa using (mem_backwardCylinder_iff.mp hq) 0
  have hclosed : IsClosed (backwardCylinder f ψ w) := by
    rw [backwardCylinder_def]
    exact isClosed_iInter fun m ↦
      ((isCompact_horizontalSlabOfContinuation hIu.isCompact hIs.isCompact (ψ (w m))).image
        (f.continuous.iterate m.1)).isClosed
  refine ⟨hH0.of_isClosed_subset hclosed hsub, ?_⟩
  obtain ⟨u_end_val, hu_end⟩ := hIu.nonempty
  obtain ⟨s₀_val, hs₀⟩ := hIs.nonempty
  let w_rev : Fin (k + 1) → Fin N := fun r ↦ w ⟨k - r.1, by omega⟩
  obtain ⟨u₀, _, hH, _⟩ :=
    exists_orbit_of_word hIu hIs f hφψ w_rev ⟨s₀_val, hs₀⟩ ⟨u_end_val, hu_end⟩
  refine ⟨(f : _ → _)^[k + 1] (u₀.1, s₀_val), mem_backwardCylinder_iff.mpr fun m ↦ ?_⟩
  let r : Fin (k + 1) := ⟨k - m.1, by omega⟩
  have hsum : k + 1 = m.1 + (r.1 + 1) := by dsimp only [r]; omega
  have hiter : (f : _ → _)^[k + 1] (u₀.1, s₀_val) =
      (f : _ → _)^[m.1] ((f : _ → _)^[r.1 + 1] (u₀.1, s₀_val)) :=
    (congr_arg (fun t ↦ (f : _ → _)^[t] (u₀.1, s₀_val)) hsum).trans
      (Function.iterate_add_apply f m.1 (r.1 + 1) (u₀.1, s₀_val))
  rw [hiter]
  have hwr : w_rev r = w m := congr_arg w (Fin.ext (by dsimp only [r]; omega))
  exact ⟨(f : _ → _)^[r.1 + 1] (u₀.1, s₀_val), hwr ▸ hH r, rfl⟩

/-- Every positive-length backward cylinder $H_{w_0, \dots, w_k}$ is compact, nonempty, and
satisfies `IsUpperHorizontalSlab I_u I_s`. -/
theorem backwardCylinder_isUpperHorizontalSlab
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    {k : ℕ} (w : Fin (k + 1) → Fin N) :
    IsCompact (backwardCylinder f ψ w) ∧
      (backwardCylinder f ψ w).Nonempty ∧
      IsUpperHorizontalSlab I_u I_s (backwardCylinder f ψ w) := by
  obtain ⟨hcomp, hne⟩ := isCompact_and_nonempty_backwardCylinder hIu hIs f hφψ w
  have hsub : backwardCylinder f ψ w ⊆ hypercylinder I_u I_s := fun q hq ↦
    horizontalSlabOfContinuation_subset_hypercylinder (ψ (w 0))
      (by simpa using (mem_backwardCylinder_iff.mp hq) 0)
  obtain ⟨s₀_val, hs₀⟩ := hIs.nonempty
  have hne_fiber (u_end : I_u) : ∃ s ∈ I_s, (u_end.1, s) ∈ backwardCylinder f ψ w := by
    let w_rev : Fin (k + 1) → Fin N := fun r ↦ w ⟨k - r.1, by omega⟩
    obtain ⟨u₀, _, hH, hend⟩ :=
      exists_orbit_of_word hIu hIs f hφψ w_rev ⟨s₀_val, hs₀⟩ u_end
    let q := (f : _ → _)^[k + 1] (u₀.1, s₀_val)
    have hq_mem : q ∈ backwardCylinder f ψ w := mem_backwardCylinder_iff.mpr fun m ↦ by
      let r : Fin (k + 1) := ⟨k - m.1, by omega⟩
      have hsum : k + 1 = m.1 + (r.1 + 1) := by dsimp only [r]; omega
      have hiter : q = (f : _ → _)^[m.1] ((f : _ → _)^[r.1 + 1] (u₀.1, s₀_val)) :=
        (congr_arg (fun t ↦ (f : _ → _)^[t] (u₀.1, s₀_val)) hsum).trans
          (Function.iterate_add_apply f m.1 (r.1 + 1) (u₀.1, s₀_val))
      rw [hiter]
      have hwr : w_rev r = w m := congr_arg w (Fin.ext (by dsimp only [r]; omega))
      exact ⟨(f : _ → _)^[r.1 + 1] (u₀.1, s₀_val), hwr ▸ hH r, rfl⟩
    refine ⟨q.2, (mem_hypercylinder_iff.mp (hsub hq_mem)).2, ?_⟩
    have hpair : (u_end.1, q.2) = q := by rw [← hend]
    rwa [hpair]
  exact ⟨hcomp, hne, isUpperHorizontalSlab_of_isClosed_in_hypercylinder hIs.isCompact hsub
    (hcomp.isClosed.preimage continuous_subtype_val) hne_fiber⟩

/-- Two-sided finite cylinder
$\Lambda_k(\omega) = \bigcap_{m \in [-k, k]} f^{-m}(V_{\omega(m)})$. -/
def twoSidedCylinder
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) (ω : ℤ → Fin N) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  ⋂ m ∈ Finset.Icc (- (k : ℤ)) k, ⇑(f ^ m) ⁻¹' verticalSlabOfContinuation f (ψ (ω m))

theorem twoSidedCylinder_def
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) (ω : ℤ → Fin N) (k : ℕ) :
    twoSidedCylinder f ψ ω k =
      ⋂ m ∈ Finset.Icc (- (k : ℤ)) k, ⇑(f ^ m) ⁻¹' verticalSlabOfContinuation f (ψ (ω m)) := by rfl

@[simp, grind =]
theorem mem_twoSidedCylinder_iff
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {ψ : Fin N → C(I_u × I_s, I_s)} {ω : ℤ → Fin N} {k : ℕ}
    {q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    q ∈ twoSidedCylinder f ψ ω k ↔
      ∀ m : ℤ, -(k : ℤ) ≤ m ∧ m ≤ k →
        (f ^ m) q ∈ verticalSlabOfContinuation f (ψ (ω m)) := by
  simp [twoSidedCylinder_def]

/-- Exact equivalence $\Lambda_k(\omega) = V_{\omega_0,\dots,\omega_k} \cap
H_{\omega_{-1},\dots,\omega_{-k}}$. -/
theorem twoSidedCylinder_eq_forward_inter_backward
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) (ω : ℤ → Fin N) (k : ℕ) :
    twoSidedCylinder f ψ ω k =
      forwardCylinder f ψ (fun m : Fin (k + 1) ↦ ω m.1) ∩
        backwardCylinder f ψ (fun m : Fin k ↦ ω (- ((m.1 : ℤ) + 1))) := by
  have himg (j : ℕ) (a : Fin N) (q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :
      q ∈ ((f : _ → _)^[j]) '' horizontalSlabOfContinuation (ψ a) ↔
        (f ^ (- ((j : ℤ) + 1))) q ∈ verticalSlabOfContinuation f (ψ a) := by
    rw [mem_verticalSlabOfContinuation_iff]
    have hstep : f ((f ^ (- ((j : ℤ) + 1))) q) = (f ^ (- (j : ℤ))) q := by
      calc f ((f ^ (- ((j : ℤ) + 1))) q)
          = (f ^ (1 : ℤ)) ((f ^ (- ((j : ℤ) + 1))) q) := by rw [zpow_one]
        _ = (f ^ (1 + (- ((j : ℤ) + 1)))) q := (homeomorph_zpow_add_apply f _ _ q).symm
        _ = (f ^ (- (j : ℤ))) q := by ring_nf
    rw [hstep]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← homeomorph_zpow_nat f j z, homeomorph_zpow_neg_cancel_left]; exact hz
    · intro h
      refine ⟨(f ^ (- (j : ℤ))) q, h, ?_⟩
      rw [← homeomorph_zpow_nat f j, homeomorph_zpow_neg_cancel]
  ext q
  simp only [mem_twoSidedCylinder_iff, mem_inter_iff, mem_forwardCylinder_iff,
    mem_backwardCylinder_iff, himg]
  constructor
  · intro h
    refine ⟨fun m ↦ ?_, fun m ↦ h (- ((m.1 : ℤ) + 1)) ⟨by omega, by omega⟩⟩
    rw [← homeomorph_zpow_nat f m.1 q]
    exact h (m.1 : ℤ) ⟨by omega, by omega⟩
  · rintro ⟨hfwd, hbwd⟩ m ⟨hm1, hm2⟩
    rcases le_or_gt 0 m with hnn | hneg
    · let j : Fin (k + 1) := ⟨m.toNat, by omega⟩
      have hj : (j.1 : ℤ) = m := Int.toNat_of_nonneg hnn
      rw [← hj, homeomorph_zpow_nat]; exact hfwd j
    · let j : Fin k := ⟨(-m - 1).toNat, by omega⟩
      have hj : - ((j.1 : ℤ) + 1) = m := by dsimp only [j]; omega
      rw [← hj]; exact hbwd j

/-- On compact disks `I_u` and `I_s`, every two-sided finite cylinder $\Lambda_k(\omega)$ is
compact, closed, and nonempty. -/
theorem isCompact_and_nonempty_twoSidedCylinder
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    (ω : ℤ → Fin N) (k : ℕ) :
    IsCompact (twoSidedCylinder f ψ ω k) ∧ (twoSidedCylinder f ψ ω k).Nonempty := by
  have hV0_comp : IsCompact (verticalSlabOfContinuation f (ψ (ω 0))) :=
    isCompact_verticalSlabOfContinuation hIu.isCompact hIs.isCompact f (hφψ (ω 0))
  have hsub : twoSidedCylinder f ψ ω k ⊆ verticalSlabOfContinuation f (ψ (ω 0)) := fun q hq ↦ by
    have h0 := (mem_twoSidedCylinder_iff.mp hq) 0 ⟨by omega, by omega⟩
    simpa [homeomorph_one_apply] using h0
  have hclosed : IsClosed (twoSidedCylinder f ψ ω k) := by
    rw [twoSidedCylinder_def]
    exact isClosed_biInter fun m _ ↦
      (isCompact_verticalSlabOfContinuation hIu.isCompact hIs.isCompact f
        (hφψ (ω m))).isClosed.preimage (f ^ m).continuous
  refine ⟨hV0_comp.of_isClosed_subset hclosed hsub, ?_⟩
  obtain ⟨u_end_val, hu_end⟩ := hIu.nonempty
  obtain ⟨s_start_val, hs_start⟩ := hIs.nonempty
  let w : Fin (2 * k + 1) → Fin N := fun r ↦ ω ((r.1 : ℤ) - k)
  obtain ⟨u₀, hV, _, _⟩ :=
    exists_orbit_of_word hIu hIs f hφψ w ⟨s_start_val, hs_start⟩ ⟨u_end_val, hu_end⟩
  let y := (u₀.1, s_start_val)
  refine ⟨(f ^ (k : ℤ)) y, mem_twoSidedCylinder_iff.mpr fun m ⟨hm1, hm2⟩ ↦ ?_⟩
  let r : Fin (2 * k + 1) := ⟨(m + k).toNat, by omega⟩
  have hr_eq : (r.1 : ℤ) = m + k := Int.toNat_of_nonneg (by omega)
  have hiter : (f ^ m) ((f ^ (k : ℤ)) y) = (f : _ → _)^[r.1] y := by
    rw [← homeomorph_zpow_add_apply, ← hr_eq, homeomorph_zpow_nat]
  have hω : w r = ω m := congr_arg ω (by dsimp only [r]; omega)
  rw [hiter, ← hω]; exact hV r

/-- Bi-infinite itinerary fiber
$\Lambda_\omega = \bigcap_{n \in \mathbb{Z}} f^{-n}(V_{\omega(n)})$. -/
def itineraryFiber
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) (ω : ℤ → Fin N) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  ⋂ n : ℤ, ⇑(f ^ n) ⁻¹' verticalSlabOfContinuation f (ψ (ω n))

theorem itineraryFiber_def
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) (ω : ℤ → Fin N) :
    itineraryFiber f ψ ω =
      ⋂ n : ℤ, ⇑(f ^ n) ⁻¹' verticalSlabOfContinuation f (ψ (ω n)) := by rfl

@[simp, grind =]
theorem mem_itineraryFiber_iff
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {ψ : Fin N → C(I_u × I_s, I_s)} {ω : ℤ → Fin N}
    {q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    q ∈ itineraryFiber f ψ ω ↔
      ∀ n : ℤ, (f ^ n) q ∈ verticalSlabOfContinuation f (ψ (ω n)) := by
  simp [itineraryFiber_def]

/-- Exhaustion $\Lambda_\omega = \bigcap_{k \in \mathbb{N}} \Lambda_k(\omega)$. -/
theorem itineraryFiber_eq_iInter_twoSidedCylinder
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) (ω : ℤ → Fin N) :
    itineraryFiber f ψ ω = ⋂ k : ℕ, twoSidedCylinder f ψ ω k := by
  ext q; simp only [mem_itineraryFiber_iff, mem_iInter, mem_twoSidedCylinder_iff]
  exact ⟨fun h k m _ ↦ h m, fun h n ↦ h n.natAbs n ⟨by omega, by omega⟩⟩

/-- Cantor intersection theorem for itinerary fibers: for every bi-infinite sequence
$\omega : \mathbb{Z} \to \mathrm{Fin}\,N$, the itinerary fiber $\Lambda_\omega$ is compact and
nonempty. -/
theorem cylinder_nonempty
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    (ω : ℤ → Fin N) :
    IsCompact (itineraryFiber f ψ ω) ∧ (itineraryFiber f ψ ω).Nonempty := by
  have hseq := isCompact_and_nonempty_twoSidedCylinder hIu hIs f hφψ ω
  rw [itineraryFiber_eq_iInter_twoSidedCylinder]
  have hclosed_inter : IsClosed (⋂ k : ℕ, twoSidedCylinder f ψ ω k) :=
    isClosed_iInter fun k ↦ (hseq k).1.isClosed
  refine ⟨(hseq 0).1.of_isClosed_subset hclosed_inter (iInter_subset _ 0),
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (twoSidedCylinder f ψ ω) (fun k q hq ↦ ?_) (fun k ↦ (hseq k).2)
      (hseq 0).1 (fun k ↦ (hseq k).1.isClosed)⟩
  exact mem_twoSidedCylinder_iff.mpr fun m ⟨hm1, hm2⟩ ↦
    (mem_twoSidedCylinder_iff.mp hq) m ⟨by omega, by omega⟩

end CylindersAndWordRealization

/-! ### Topological Horseshoe Invariant Set and Semi-Conjugacy to the Full Shift -/

section TopologicalHorseshoe

variable {n_u n_s N : ℕ}
  {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
  {I_s : Set (EuclideanSpace ℝ (Fin n_s))}

/-- Invariant horseshoe set $\Lambda = \bigcup_{\omega \in \Sigma_N} \Lambda_\omega$. -/
def horseshoeInvariantSet
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  ⋃ ω : ℤ → Fin N, itineraryFiber f ψ ω

theorem horseshoeInvariantSet_def
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) :
    horseshoeInvariantSet f ψ = ⋃ ω : ℤ → Fin N, itineraryFiber f ψ ω := by rfl

@[simp, grind =]
theorem mem_horseshoeInvariantSet_iff
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {ψ : Fin N → C(I_u × I_s, I_s)}
    {q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    q ∈ horseshoeInvariantSet f ψ ↔ ∃ ω : ℤ → Fin N, q ∈ itineraryFiber f ψ ω := by
  simp [horseshoeInvariantSet_def]

/-- Characterization $\Lambda = \bigcap_{n \in \mathbb{Z}} f^{-n}\!\left(\bigcup_{a \in
\mathrm{Fin}\,N} V_a\right)$. -/
theorem horseshoeInvariantSet_eq_iInter
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : Fin N → C(I_u × I_s, I_s)) :
    horseshoeInvariantSet f ψ =
      ⋂ n : ℤ, ⇑(f ^ n) ⁻¹' (⋃ a : Fin N, verticalSlabOfContinuation f (ψ a)) := by
  ext q
  simp only [mem_horseshoeInvariantSet_iff, mem_itineraryFiber_iff, mem_iInter, mem_preimage,
    mem_iUnion]
  exact ⟨fun ⟨ω, hω⟩ n ↦ ⟨ω n, hω n⟩, fun h ↦ by choose ω hω using h; exact ⟨ω, hω⟩⟩

/-- Identification of the horseshoe invariant set with the maximal invariant subset of $R$:
under the slice decomposition $f(d(s)) \cap R = \bigcup_{i} h_i(s)$,
$\Lambda = \bigcap_{k \in \mathbb{Z}} f^k(R)$. -/
theorem horseshoeInvariantSet_eq_maximalInvariant
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    (hunion : ∀ s : I_s,
      f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s =
        ⋃ i : Fin N, continuedHorizontalSlice (ψ i) s) :
    horseshoeInvariantSet f ψ = ⋂ k : ℤ, ⇑(f ^ k) '' hypercylinder I_u I_s := by
  rw [horseshoeInvariantSet_eq_iInter f ψ, iUnion_verticalSlabOfContinuation_eq f hφψ hunion]
  ext q
  simp only [mem_iInter, mem_preimage, mem_inter_iff]
  constructor
  · intro h k
    exact ⟨(f ^ (-k)) q, (h (-k)).1, homeomorph_zpow_neg_cancel f k q⟩
  · intro h n
    have hmem (m : ℤ) : (f ^ m) q ∈ hypercylinder I_u I_s := by
      obtain ⟨z, hz, hzq⟩ := h (-m)
      have hmz : (f ^ m) q = z := by
        rw [← hzq, ← homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero, homeomorph_one_apply]
      rwa [hmz]
    refine ⟨hmem n, ?_⟩
    have hstep : f ((f ^ n) q) = (f ^ (1 + n)) q := by
      calc f ((f ^ n) q) = (f ^ (1 : ℤ)) ((f ^ n) q) := by rw [zpow_one]
        _ = (f ^ (1 + n)) q := (homeomorph_zpow_add_apply f 1 n q).symm
    rw [hstep]; exact hmem (1 + n)

/-- **Topological horseshoe semi-conjugacy to the full shift** (product hypercylinder form):
if $f : \mathbb{R}^{n_u} \times \mathbb{R}^{n_s} \to \mathbb{R}^{n_u} \times \mathbb{R}^{n_s}$ is a
homeomorphism satisfying `HasDisjointHorizontalSlices N f I_u I_s` over compact topological disks
$I^u$ and $I^s$ with $N \ge 1$, then there exists a nonempty compact $f$-invariant set
$\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f^k(R)$ such that $f|_\Lambda$ is topologically
semi-conjugate to the full left shift on $\mathrm{Fin}\,N^\mathbb{Z}$. -/
theorem exists_invariant_semiconj_fullShift [NeZero N]
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N f I_u I_s) :
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
      (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' hypercylinder I_u I_s) ∧
      (∃ π : Λ → (ℤ → Fin N),
        Dynamics.IsTopologicalSemiconj π (hmaps.restrict f Λ Λ)
          (SymbolicDynamics.FullShift.shift (1 : ℤ))) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin N) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  classical
  obtain ⟨φ, ψ, hφψ, hslice⟩ := exists_continuous_horizontalSlices f hIu hIs hcross
  let V : Fin N → Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
    fun a ↦ verticalSlabOfContinuation f (ψ a)
  have hV_disj : Pairwise (Disjoint on V) :=
    pairwise_disjoint_verticalSlabOfContinuation f
      (pairwise_disjoint_horizontalSlabOfContinuation f hφψ fun s ↦ (hslice s).2.1)
  have hV_comp (a : Fin N) : IsCompact (V a) :=
    isCompact_verticalSlabOfContinuation hIu.isCompact hIs.isCompact f (hφψ a)
  have hV_sub (a : Fin N) : V a ⊆ hypercylinder I_u I_s :=
    verticalSlabOfContinuation_subset_hypercylinder f (hφψ a)
  let U_V := ⋃ a : Fin N, V a
  have hUV_comp : IsCompact U_V := isCompact_iUnion hV_comp
  have hUV_sub : U_V ⊆ hypercylinder I_u I_s := iUnion_subset hV_sub
  let Λ := horseshoeInvariantSet f ψ
  have hΛ_iInter : Λ = ⋂ n : ℤ, ⇑(f ^ n) ⁻¹' U_V := horseshoeInvariantSet_eq_iInter f ψ
  have hmaps : MapsTo f Λ Λ := fun q hq ↦ by
    rw [hΛ_iInter, mem_iInter] at hq ⊢
    intro n
    have hstep : (f ^ n) (f q) = (f ^ (n + 1)) q := by
      calc (f ^ n) (f q) = (f ^ n) ((f ^ (1 : ℤ)) q) := by rw [zpow_one]
        _ = (f ^ (n + 1)) q := (homeomorph_zpow_add_apply f n 1 q).symm
    change (f ^ n) (f q) ∈ U_V; rw [hstep]; exact hq (n + 1)
  have hmaps_inv : MapsTo f.symm Λ Λ := fun q hq ↦ by
    rw [hΛ_iInter, mem_iInter] at hq ⊢
    intro n
    have hstep : (f ^ n) (f.symm q) = (f ^ (n + (-1))) q := by
      calc (f ^ n) (f.symm q) = (f ^ n) ((f ^ (-1 : ℤ)) q) := by rw [zpow_neg_one]; rfl
        _ = (f ^ (n + (-1))) q := (homeomorph_zpow_add_apply f n (-1) q).symm
    change (f ^ n) (f.symm q) ∈ U_V; rw [hstep]; exact hq (n + (-1))
  have hΛ_ne : Λ.Nonempty := by
    obtain ⟨q, hq⟩ := (cylinder_nonempty hIu hIs f hφψ (fun _ : ℤ ↦ (0 : Fin N))).2
    exact ⟨q, mem_horseshoeInvariantSet_iff.mpr ⟨_, hq⟩⟩
  have hΛ_comp : IsCompact Λ := by
    have hR_comp : IsCompact (hypercylinder I_u I_s) :=
      hypercylinder_def I_u I_s ▸ hIu.isCompact.prod hIs.isCompact
    have hclosed : IsClosed Λ := by
      rw [hΛ_iInter]
      exact isClosed_iInter fun n ↦ hUV_comp.isClosed.preimage (f ^ n).continuous
    have hsub0 : Λ ⊆ hypercylinder I_u I_s := fun q hq ↦ by
      rw [hΛ_iInter, mem_iInter] at hq
      have h0 : (f ^ (0 : ℤ)) q ∈ U_V := hq 0
      rw [zpow_zero, homeomorph_one_apply] at h0; exact hUV_sub h0
    exact hR_comp.of_isClosed_subset hclosed hsub0
  have hΛ_img : f '' Λ = Λ := by
    refine Subset.antisymm hmaps.image_subset fun q hq ↦ ?_
    exact ⟨f.symm q, hmaps_inv hq, f.apply_symm_apply q⟩
  have hΛ_sub_iter : Λ ⊆ ⋂ k : ℤ, ⇑(f ^ k) '' hypercylinder I_u I_s := fun q hq ↦ by
    rw [mem_iInter]; intro k
    rw [hΛ_iInter, mem_iInter] at hq
    have hk : (f ^ (-k)) q ∈ U_V := hq (-k)
    exact ⟨(f ^ (-k)) q, hUV_sub hk, homeomorph_zpow_neg_cancel f k q⟩
  have hex_a (x : Λ) (n : ℤ) : ∃ a : Fin N, (f ^ n) x.1 ∈ V a := by
    have hx : x.1 ∈ ⋂ m : ℤ, ⇑(f ^ m) ⁻¹' U_V := Eq.mp (congr_arg (x.1 ∈ ·) hΛ_iInter) x.2
    exact mem_iUnion.mp (mem_iInter.mp hx n)
  let π : Λ → (ℤ → Fin N) := fun x n ↦ (hex_a x n).choose
  have hπ_mem (x : Λ) (n : ℤ) : (f ^ n) x.1 ∈ V (π x n) := (hex_a x n).choose_spec
  have hπ_iff (x : Λ) (n : ℤ) (a : Fin N) : π x n = a ↔ (f ^ n) x.1 ∈ V a := by
    refine ⟨fun h ↦ h ▸ hπ_mem x n, fun ha ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hV_disj hne) (hπ_mem x n) ha
  have hπ_cont : Continuous π := by
    rw [continuous_pi_iff]; intro n
    refine continuous_iff_isClosed.mpr fun S _ ↦ ?_
    have heq : (fun x : Λ ↦ π x n) ⁻¹' S = ⋃ a ∈ S, {x : Λ | (f ^ n) x.1 ∈ V a} := by
      ext x; simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, ← hπ_iff]
      exact ⟨fun h ↦ ⟨π x n, h, rfl⟩, fun ⟨a, haS, hxa⟩ ↦ hxa ▸ haS⟩
    rw [heq]
    exact (Set.toFinite S).isClosed_biUnion fun a _ ↦
      (hV_comp a).isClosed.preimage ((f ^ n).continuous.comp continuous_subtype_val)
  have hπ_surj : Surjective π := fun ω ↦ by
    obtain ⟨q, hq⟩ := (cylinder_nonempty hIu hIs f hφψ ω).2
    let x : Λ := ⟨q, mem_horseshoeInvariantSet_iff.mpr ⟨ω, hq⟩⟩
    exact ⟨x, funext fun n ↦ (hπ_iff x n (ω n)).mpr (mem_itineraryFiber_iff.mp hq n)⟩
  have hπ_semi : Semiconj π (hmaps.restrict f Λ Λ)
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) := fun x ↦ funext fun n ↦ by
    rw [SymbolicDynamics.FullShift.shift_apply, hπ_iff]
    have hstep : (f ^ n) (f x.1) = (f ^ (1 + n)) x.1 := by
      calc (f ^ n) (f x.1) = (f ^ n) ((f ^ (1 : ℤ)) x.1) := by rw [zpow_one]
        _ = (f ^ (n + 1)) x.1 := (homeomorph_zpow_add_apply f n 1 x.1).symm
        _ = (f ^ (1 + n)) x.1 := by rw [add_comm]
    change (f ^ n) (f x.1) ∈ V (π x (1 + n)); rw [hstep]; exact hπ_mem x (1 + n)
  have htop_semi : Dynamics.IsTopologicalSemiconj π (hmaps.restrict f Λ Λ)
      (SymbolicDynamics.FullShift.shift (1 : ℤ)) :=
    Dynamics.isTopologicalSemiconj_iff.mpr ⟨hπ_cont, hπ_surj, hπ_semi⟩
  exact ⟨Λ, hmaps, hΛ_ne, hΛ_comp, hΛ_img, hΛ_sub_iter, ⟨π, htop_semi⟩,
    Dynamics.isTopologicalFactor_iff.mpr ⟨π, htop_semi⟩⟩

/-- **Topological horseshoe semi-conjugacy to the full shift** (ambient $\mathbb{R}^n$ split-space
form): given a coordinate homeomorphism `split` identifying a subset $R \subseteq \mathbb{R}^n$
with the compact product hypercylinder $I^u \times I^s$, if the induced product map satisfies
`HasDisjointHorizontalSlices N`, then $f$ admits a nonempty compact invariant set
$\Lambda \subseteq \bigcap_{k \in \mathbb{Z}} f^k(R)$ on which $f|_\Lambda$ has the full shift on
$N$ symbols as a topological factor. -/
theorem exists_invariant_semiconj_fullShift_of_split
    {n n_u n_s N : ℕ} [NeZero N]
    (split : EuclideanSpace ℝ (Fin n) ≃ₜ
      EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))
    (f : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    {R : Set (EuclideanSpace ℝ (Fin n))}
    {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    (hR : split '' R = hypercylinder I_u I_s)
    (hIu : IsTopologicalDisk n_u I_u)
    (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N (split.symm.trans (f.trans split)) I_u I_s) :
    ∃ (Λ : Set (EuclideanSpace ℝ (Fin n))) (hmaps : MapsTo f Λ Λ),
      Λ.Nonempty ∧ IsCompact Λ ∧ f '' Λ = Λ ∧
      Λ ⊆ (⋂ k : ℤ, ⇑(f ^ k) '' R) ∧
      Dynamics.IsTopologicalFactor
        (SymbolicDynamics.FullShift.shift (A := Fin N) (1 : ℤ))
        (hmaps.restrict f Λ Λ) := by
  let f_prod := split.symm.trans (f.trans split)
  have h_semi_symm : Semiconj split.symm f_prod f :=
    fun q ↦ split.symm_apply_apply (f (split.symm q))
  have htop_symm : Dynamics.IsTopologicalSemiconj split.symm f_prod f :=
    Dynamics.isTopologicalSemiconj_iff.mpr
      ⟨split.symm.continuous, split.symm.surjective, h_semi_symm⟩
  have h_semi_split : Semiconj split f f_prod := fun x ↦
    congr_arg (fun z ↦ split (f z)) (split.symm_apply_apply x).symm
  obtain ⟨Λ₀, hmaps₀, hΛ₀_ne, hΛ₀_comp, hΛ₀_img, hΛ₀_sub, ⟨π₀, hπ₀⟩, -⟩ :=
    exists_invariant_semiconj_fullShift f_prod hIu hIs hcross
  let Λ : Set (EuclideanSpace ℝ (Fin n)) := split.symm '' Λ₀
  have hmaps : MapsTo f Λ Λ := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨f_prod q, hmaps₀ hq, h_semi_symm q⟩
  have hΛ_img : f '' Λ = Λ := by
    calc f '' (split.symm '' Λ₀)
        = (f ∘ split.symm) '' Λ₀ := (image_comp f split.symm Λ₀).symm
      _ = (split.symm ∘ f_prod) '' Λ₀ := by
          rw [show (f : _ → _) ∘ split.symm = split.symm ∘ f_prod from
            funext fun q ↦ (h_semi_symm q).symm]
      _ = split.symm '' (f_prod '' Λ₀) := image_comp split.symm f_prod Λ₀
      _ = Λ := by rw [hΛ₀_img]
  have hR_symm : split.symm '' hypercylinder I_u I_s = R := by
    rw [← hR, ← image_comp]; simp
  have hΛ_sub : Λ ⊆ ⋂ k : ℤ, ⇑(f ^ k) '' R := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_iInter]; intro k
    obtain ⟨w, hw, rfl⟩ := mem_iInter.mp (hΛ₀_sub hq) k
    refine ⟨split.symm w, hR_symm ▸ mem_image_of_mem split.symm hw, ?_⟩
    exact ((htop_symm.homeomorph_zpow k).eq w).symm
  have hsplit_maps (x : Λ) : split x.1 ∈ Λ₀ := by
    obtain ⟨q, hq, hxq⟩ := x.2
    rwa [← hxq, split.apply_symm_apply]
  let e_Λ : Λ → Λ₀ := fun x ↦ ⟨split x.1, hsplit_maps x⟩
  have he_cont : Continuous e_Λ := (split.continuous.comp continuous_subtype_val).subtype_mk _
  have he_surj : Surjective e_Λ := fun q ↦
    ⟨⟨split.symm q.1, ⟨q.1, q.2, rfl⟩⟩, Subtype.ext (split.apply_symm_apply q.1)⟩
  have he_semi : Semiconj e_Λ (hmaps.restrict f Λ Λ) (hmaps₀.restrict f_prod Λ₀ Λ₀) :=
    fun x ↦ Subtype.ext (h_semi_split x.1)
  have he_top : Dynamics.IsTopologicalSemiconj e_Λ
      (hmaps.restrict f Λ Λ) (hmaps₀.restrict f_prod Λ₀ Λ₀) :=
    Dynamics.isTopologicalSemiconj_iff.mpr ⟨he_cont, he_surj, he_semi⟩
  exact ⟨Λ, hmaps, hΛ₀_ne.image split.symm, hΛ₀_comp.image split.symm.continuous,
    hΛ_img, hΛ_sub, Dynamics.isTopologicalFactor_iff.mpr ⟨π₀ ∘ e_Λ, hπ₀.comp he_top⟩⟩

/-- Existence of $N$ pairwise disjoint horizontal slabs decomposing $f(R) \cap R$ (product
hypercylinder form). -/
theorem exists_disjoint_horizontalSlabs
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N f I_u I_s) :
    ∃ H : Fin N → Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)),
      (∀ i : Fin N, IsHorizontalSlab I_u I_s (H i)) ∧
      Pairwise (Disjoint on H) ∧
      f '' hypercylinder I_u I_s ∩ hypercylinder I_u I_s = ⋃ i : Fin N, H i := by
  obtain ⟨φ, ψ, hφψ, hslice⟩ := exists_continuous_horizontalSlices f hIu hIs hcross
  refine ⟨fun i ↦ horizontalSlabOfContinuation (ψ i),
    fun i ↦ isHorizontalSlab_horizontalSlabOfContinuation hIu hIs (ψ i),
    pairwise_disjoint_horizontalSlabOfContinuation f hφψ fun s ↦ (hslice s).2.1, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨q, hqR, rfl⟩, hfqR⟩
    obtain ⟨hq1, hq2⟩ := mem_hypercylinder_iff.mp hqR
    let s : I_s := ⟨q.2, hq2⟩
    have hmem : f q ∈ f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s :=
      ⟨⟨q, mem_horizontalDisk_iff.mpr ⟨hq1, rfl⟩, rfl⟩, hfqR⟩
    rw [(hslice s).2.2, mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact mem_iUnion.mpr ⟨i, (horizontalSlabOfContinuation_def (ψ i)).symm ▸
      mem_iUnion.mpr ⟨s, hi⟩⟩
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rw [horizontalSlabOfContinuation_def, mem_iUnion] at hi
    obtain ⟨s, hs⟩ := hi
    have hmem : p ∈ f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s :=
      (hslice s).2.2.symm ▸ mem_iUnion.mpr ⟨i, hs⟩
    obtain ⟨⟨q, hq, rfl⟩, hfqR⟩ := hmem
    obtain ⟨hq1, hq2⟩ := mem_horizontalDisk_iff.mp hq
    exact ⟨⟨q, mem_hypercylinder_iff.mpr ⟨hq1, hq2 ▸ s.2⟩, rfl⟩, hfqR⟩

/-- Existence of $N$ pairwise disjoint horizontal slabs decomposing $f(R) \cap R$ (ambient
$\mathbb{R}^n$ split-space form). -/
theorem exists_disjoint_horizontalSlabs_of_split
    {n n_u n_s N : ℕ}
    (split : EuclideanSpace ℝ (Fin n) ≃ₜ
      EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))
    (f : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    {R : Set (EuclideanSpace ℝ (Fin n))}
    {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
    {I_s : Set (EuclideanSpace ℝ (Fin n_s))}
    (hR : split '' R = hypercylinder I_u I_s)
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N (split.symm.trans (f.trans split)) I_u I_s) :
    ∃ H : Fin N → Set (EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin N, IsHorizontalSlab I_u I_s (split '' H i)) ∧
      Pairwise (Disjoint on H) ∧
      f '' R ∩ R = ⋃ i : Fin N, H i := by
  let f_prod := split.symm.trans (f.trans split)
  obtain ⟨H₀, hH₀_slab, hH₀_disj, hH₀_union⟩ :=
    exists_disjoint_horizontalSlabs f_prod hIu hIs hcross
  let H : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ split.symm '' H₀ i
  have hsplit_H (i : Fin N) : split '' H i = H₀ i := by
    change split '' (split.symm '' H₀ i) = H₀ i
    rw [← image_comp]; simp
  have hR_symm : split.symm '' hypercylinder I_u I_s = R := by
    rw [← hR, ← image_comp]; simp
  have hf_img : f '' R = split.symm '' (f_prod '' hypercylinder I_u I_s) := by
    calc f '' R = f '' (split.symm '' hypercylinder I_u I_s) := by rw [hR_symm]
      _ = (f ∘ split.symm) '' hypercylinder I_u I_s := (image_comp f split.symm _).symm
      _ = (split.symm ∘ f_prod) '' hypercylinder I_u I_s := by
          rw [show (f : _ → _) ∘ split.symm = split.symm ∘ f_prod from
            funext fun q ↦ (split.symm_apply_apply (f (split.symm q))).symm]
      _ = split.symm '' (f_prod '' hypercylinder I_u I_s) := image_comp split.symm f_prod _
  refine ⟨H, fun i ↦ hsplit_H i ▸ hH₀_slab i, fun i j hij ↦ ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
    exact Set.disjoint_left.mp (hH₀_disj hij) hy₁ (split.symm.injective hxy ▸ hy₂)
  · calc f '' R ∩ R
        = split.symm '' (f_prod '' hypercylinder I_u I_s) ∩
            split.symm '' hypercylinder I_u I_s := by rw [hf_img, hR_symm]
      _ = split.symm '' (f_prod '' hypercylinder I_u I_s ∩ hypercylinder I_u I_s) :=
          (Set.image_inter split.symm.injective).symm
      _ = split.symm '' (⋃ i : Fin N, H₀ i) := by rw [hH₀_union]
      _ = ⋃ i : Fin N, H i := Set.image_iUnion

end TopologicalHorseshoe

end Papers.arxiv_2509_08251
