module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Koch, Paul J. Truman, "Constructing
   skew bracoids via abelian maps, and solutions to the {Y}ang-{B}axter equation",
   arXiv:2501.17624, https://arxiv.org/abs/2501.17624. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17624.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Strong Left Ideals of $(G, \circ, \cdot)$ (`arXiv:2501.17624`, Section 2)

This module formalizes Section 2 of Alan Koch and Paul J. Truman, *Constructing skew bracoids via
abelian maps, and solutions to the Yang--Baxter equation* (`arXiv:2501.17624`):

- **Proposition `bigCirc`**: For $\psi \in \mathrm{Ab}(G)$ and $H \le (G, \cdot)$, the following
  are equivalent:
  1. $H$ is a strong left ideal of $(G, \circ, \cdot)$ (`BiSkewBrace.Swap (BiSkew ψ)`);
  2. $H$ is a strong left ideal of $(G, \circ', \cdot)$
     (`SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))`);
  3. $[G, \phi(H)] \le H$ (`commutatorPhiLe ψ H`).
- **Corollary `bigCirccor` and Remarks `cosetshmoset`, `whocares`**: Under $[G, \phi(H)] \le H$,
  $(G, \cdot, G/H, \circ, \odot)$ and $(G, \cdot, G/H, \circ', \odot)$ are skew bracoids via
  $g \odot xH = gxH$; $(G, \circ)$-cosets satisfy $y \circ H = yH$; and if $H \trianglelefteq
  (G, \cdot)$ as well, then $H$ acts trivially on $G/H$ so the bracoid is not reduced unless
  $H = \{1\}$ and induces the quotient brace $(G/H, \circ, \cdot)$.
- **Section 2 general and concrete examples**:
  - Example 2.5 (`norm`): $H = \ker \psi$ satisfies $\phi(H) = H$ and $[G, \phi(H)] \le H$, and
    reduces to a brace;
  - Example 2.6 (`fix`): $H = \mathrm{fix}(\psi) = \ker \phi$ satisfies $[G, \phi(H)] = \{e\}
    \le H$, induces the isomorphic skew bracoid $(G, \cdot, \phi(G), \cdot, \odot)$ with
    $g \odot \phi(x) = \phi(g x)$ (`phiRangeAddEquiv_smul`), and is normal in $(G, \cdot)$ iff
    $\mathrm{fix}(\psi) \le Z(G)$;
  - Example 2.7 ($\widehat{H}$): $\widehat{H} = \{h \in G \mid \phi(h) \in Z(G)\}$ satisfies
    $\mathrm{fix}(\psi) \le \widehat{H}$ and $[G, \phi(\widehat{H})] \le \widehat{H}$;
  - Example 2.8 ($D_4$): $G = D_4$ with $\psi(r) = rs, \psi(s) = e$ has $\ker \psi = \langle r^2,
    s \rangle$, $\mathrm{fix}(\psi) = \langle rs \rangle$, $\widehat{H} = \langle r^2, rs
    \rangle$;
  - Example 2.9 ($H = \ker(\psi) H_1$ and $C_{pq} \rtimes (C_2 \times C_2)$): for
    $H_1 \le \mathrm{fix}(\psi)$, $\phi(\ker(\psi) H_1) = \ker(\psi)$ and
    $[G, \phi(H)] \le H$; on $C_n \rtimes (C_2 \times C_2)$ with odd $n > 1$ (in particular
    $n = p q$ for primes $2 < p < q$), $\ker \psi = \langle x \rangle$,
    $\mathrm{fix}(\psi) = \widehat{H} = \langle y, z \rangle$, and $H_1 = \langle y \rangle,
    \langle z \rangle, \langle y z \rangle$ give three pairwise distinct strong left ideals
    distinct from $\ker \psi$, $\mathrm{fix}(\psi)$, and $\widehat{H}$.

## Main declarations

- `Papers.arxiv_2501_17624.isStrongLeftIdeal_swap_iff_commutatorPhiLe`,
  `Papers.arxiv_2501_17624.isStrongLeftIdeal_swap_iff_opp`,
  `Papers.arxiv_2501_17624.bigCirc_tfae`: Proposition 2.1.
- `Papers.arxiv_2501_17624.bigCircBracoid`, `Papers.arxiv_2501_17624.bigCircOppBracoid`,
  `Papers.arxiv_2501_17624.circle_coset_eq_dot_coset`,
  `Papers.arxiv_2501_17624.actionKer_bigCircBracoid_of_normal`,
  `Papers.arxiv_2501_17624.quotientSwapBrace`: Corollary 2.2 and Remarks 2.3–2.4.
- `Papers.arxiv_2501_17624.phiRangeBracoid`, `Papers.arxiv_2501_17624.phiRangeAddEquiv_smul`,
  `Papers.arxiv_2501_17624.normal_fixedSubgroup_iff_le_center`,
  `Papers.arxiv_2501_17624.centerPullbackSubgroup`,
  `Papers.arxiv_2501_17624.commutatorPhiLe_centerPullbackSubgroup`,
  `Papers.arxiv_2501_17624.phi_image_ker_sup_eq_ker`,
  `Papers.arxiv_2501_17624.commutatorPhiLe_ker_sup_of_le_fixedSubgroup`: general examples of
  Section 2.
- `Papers.arxiv_2501_17624.d4AbelianMap`,
  `Papers.arxiv_2501_17624.semidirectAbelianMap`,
  `Papers.arxiv_2501_17624.semidirectAbelianMap_ker_eq`,
  `Papers.arxiv_2501_17624.semidirectAbelianMap_fixedSubgroup_eq`,
  `Papers.arxiv_2501_17624.semidirectAbelianMap_centerPullback_eq_of_odd`,
  `Papers.arxiv_2501_17624.semidirectAbelianMap_three_ideals_distinct`: concrete $D_4$ and
  $C_{pq} \rtimes (C_2 \times C_2)$ examples.

## Source correspondence

- `Bracoids_and_Abelian_Maps.tex` Section 2 (Proposition 2.1, Corollary 2.2, Remarks 2.3–2.4,
  and Examples 2.5–2.9).
-/

@[expose] public section

namespace Papers.arxiv_2501_17624

open Group Group.AbelianMap Group.AbelianMap.BiSkew

section BigCirc

variable {G : Type*} [Group G] (ψ : AbelianMap G G)

/-- Helper equivalence: any subbrace `S` of `BiSkewBrace.Swap (BiSkew ψ)` with carrier
`{x | x.val.val ∈ H}` is a strong left ideal iff `[φ(G), φ(H)] ≤ H` and `[ψ(G), φ(H)] ≤ H`. -/
private theorem isStrongLeftIdeal_swap_of_carrier (H : Subgroup G)
    (S : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)))
    (hS : ∀ x, x ∈ S ↔ x.val.val ∈ H) :
    S.IsStrongLeftIdeal ↔
      (∀ g : G, ∀ h ∈ H, ψ.phi g * ψ.phi h * (ψ.phi g)⁻¹ * (ψ.phi h)⁻¹ ∈ H) ∧
      (∀ g : G, ∀ h ∈ H, ψ g * ψ.phi h * (ψ g)⁻¹ * (ψ.phi h)⁻¹ ∈ H) := by
  rw [SkewLeftBrace.Subbrace.isStrongLeftIdeal_iff, SkewLeftBrace.Subbrace.isLeftIdeal_iff]
  constructor
  · rintro ⟨hL, hN⟩
    refine ⟨fun g h hh ↦ ?_, fun g h hh ↦ ?_⟩
    · have h1 := hN.conj_mem (BiSkewBrace.Swap.of (BiSkew.of h))
        ((hS _).mpr hh) (BiSkewBrace.Swap.of (BiSkew.of g))
      rw [SkewLeftBrace.Subbrace.mem_toAddSubgroup, hS] at h1
      have heq : (BiSkewBrace.Swap.of (BiSkew.of g : BiSkew ψ) +
          BiSkewBrace.Swap.of (BiSkew.of h : BiSkew ψ) +
          -BiSkewBrace.Swap.of (BiSkew.of g : BiSkew ψ)).val.val =
          ψ.phi g * ψ.phi h * (ψ.phi g)⁻¹ * (ψ.phi h)⁻¹ * h := by
        simpa only [BiSkewBrace.Swap.val_add, BiSkewBrace.Swap.val_neg, BiSkewBrace.Swap.val_of]
          using mul_conj_val (BiSkew.of g : BiSkew ψ) (BiSkew.of h : BiSkew ψ)
      rw [heq] at h1
      have h2 := H.mul_mem h1 (H.inv_mem hh)
      simpa only [mul_inv_cancel_right] using h2
    · have h1 := hL (BiSkewBrace.Swap.of (BiSkew.of g : BiSkew ψ))
        (BiSkewBrace.Swap.of (BiSkew.of h : BiSkew ψ)) ((hS _).mpr hh)
      rw [hS, swap_lambdaFun_val] at h1
      have h2 := H.mul_mem h1 (H.inv_mem hh)
      simpa only [mul_inv_cancel_right] using h2
  · rintro ⟨hPhi, hPsi⟩
    refine ⟨fun a x hx ↦ ?_, ⟨fun x hx g ↦ ?_⟩⟩
    · rw [hS]
      have ha : a = BiSkewBrace.Swap.of a.val := rfl
      have hx' : x = BiSkewBrace.Swap.of x.val := rfl
      rw [ha, hx', swap_lambdaFun_val]
      exact H.mul_mem (hPsi a.val.val x.val.val ((hS x).mp hx)) ((hS x).mp hx)
    · rw [SkewLeftBrace.Subbrace.mem_toAddSubgroup, hS]
      change (g.val * x.val * g.val⁻¹).val ∈ H
      rw [mul_conj_val]
      exact H.mul_mem (hPhi g.val.val x.val.val ((hS x).mp hx)) ((hS x).mp hx)

/-- A subgroup $H \le (G, \cdot)$ gives a strong left ideal of the swapped bi-skew brace
$(G, \circ, \cdot)$ if and only if $[G, \phi(H)] \le H$. -/
theorem isStrongLeftIdeal_swap_iff_commutatorPhiLe (H : Subgroup G) :
    (∃ S : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)),
        (∀ x, x ∈ S ↔ x.val.val ∈ H) ∧ S.IsStrongLeftIdeal) ↔
      commutatorPhiLe ψ H := by
  constructor
  · rintro ⟨S, hS, hStrong⟩ g h hh
    obtain ⟨hPhi, hPsi⟩ := (isStrongLeftIdeal_swap_of_carrier ψ H S hS).mp hStrong
    have h1' : (ψ.phi g⁻¹)⁻¹ * ψ.phi h * ((ψ.phi g⁻¹)⁻¹)⁻¹ * (ψ.phi h)⁻¹ ∈ H := by
      have hh1 := hPhi (ψ.circleInv g⁻¹) h hh
      have heq : ψ.phi (ψ.circleInv g⁻¹) = (ψ.phi g⁻¹)⁻¹ := ψ.phi_circleInv g⁻¹
      exact heq ▸ hh1
    have h2 : ψ g * ψ.phi h * (ψ g)⁻¹ * (ψ.phi h)⁻¹ ∈ H := hPsi g h hh
    set h_1 := (ψ.phi g⁻¹)⁻¹ * ψ.phi h * ((ψ.phi g⁻¹)⁻¹)⁻¹ * (ψ.phi h)⁻¹
    set h_2 := ψ g * ψ.phi h * (ψ g)⁻¹ * (ψ.phi h)⁻¹
    have h12 : h_1 ∈ H := h1'
    have h22 : h_2 ∈ H := h2
    have h3 : ψ g * ψ.phi h_1 * (ψ g)⁻¹ * (ψ.phi h_1)⁻¹ ∈ H := hPsi g h_1 h12
    have hprod := H.mul_mem (H.mul_mem h3 h12) h22
    have heq : ψ g * ψ.phi h_1 * (ψ g)⁻¹ * (ψ.phi h_1)⁻¹ * h_1 * h_2 =
        g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ := by
      have hg : g = ψ g * (ψ.phi g⁻¹)⁻¹ := (ψ.psi_mul_phi_inv_inv g).symm
      have hc1 : ψ h_1⁻¹ = 1 := by
        simp only [h_1, map_inv, map_mul, mul_inv_rev, inv_inv]
        have hc : (ψ (ψ.phi g⁻¹))⁻¹ * (ψ (ψ.phi h))⁻¹ =
            (ψ (ψ.phi h))⁻¹ * (ψ (ψ.phi g⁻¹))⁻¹ := by
          rw [← map_inv, ← map_inv, ψ.comm]
        calc
          ψ (ψ.phi h) * ((ψ (ψ.phi g⁻¹))⁻¹ * ((ψ (ψ.phi h))⁻¹ * ψ (ψ.phi g⁻¹)))
              = ψ (ψ.phi h) * ((ψ (ψ.phi g⁻¹))⁻¹ * (ψ (ψ.phi h))⁻¹) * ψ (ψ.phi g⁻¹) := by group
          _ = ψ (ψ.phi h) * ((ψ (ψ.phi h))⁻¹ * (ψ (ψ.phi g⁻¹))⁻¹) * ψ (ψ.phi g⁻¹) := by
            rw [hc]
          _ = (ψ (ψ.phi h) * (ψ (ψ.phi h))⁻¹) * ((ψ (ψ.phi g⁻¹))⁻¹ * ψ (ψ.phi g⁻¹)) := by group
          _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
      have hphi_h1 : ψ.phi h_1 = h_1 := by
        rw [ψ.phi_apply, hc1, mul_one]
      have hg_inv : g⁻¹ = ψ.phi g⁻¹ * (ψ g)⁻¹ := by
        rw [← inv_inv (ψ.phi g⁻¹), ← mul_inv_rev, ← hg]
      rw [hphi_h1]
      calc
        ψ g * h_1 * (ψ g)⁻¹ * h_1⁻¹ * h_1 * h_2
            = ψ g * h_1 * (ψ g)⁻¹ * h_2 := by group
        _ = (ψ g * (ψ.phi g⁻¹)⁻¹) * ψ.phi h * (ψ.phi g⁻¹ * (ψ g)⁻¹) * (ψ.phi h)⁻¹ := by
          simp only [h_1, h_2, inv_inv]; group
        _ = g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ := by
          rw [← hg, ← hg_inv]
    exact heq ▸ hprod
  · intro hC
    refine ⟨subbraceSwapOfCommutatorPhiLe ψ H hC, fun _ ↦ Iff.rfl, ?_⟩
    rw [isStrongLeftIdeal_swap_of_carrier ψ H _ (fun _ ↦ Iff.rfl)]
    exact ⟨fun g h hh ↦ hC (ψ.phi g) h hh, fun g h hh ↦ hC (ψ g) h hh⟩

/-- A subgroup $H \le (G, \cdot)$ gives a strong left ideal of $(G, \circ, \cdot)$ if and only if
it gives a strong left ideal of the opposite brace $(G, \circ', \cdot)$. -/
theorem isStrongLeftIdeal_swap_iff_opp (H : Subgroup G) :
    (∃ S : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)),
        (∀ x, x ∈ S ↔ x.val.val ∈ H) ∧ S.IsStrongLeftIdeal) ↔
      (∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))),
        (∀ y, y ∈ T ↔ y.unop.val.val ∈ H) ∧ T.IsStrongLeftIdeal) := by
  constructor
  · rintro ⟨S, hS, hStrong⟩
    refine ⟨SkewLeftBrace.Opposite.subbraceEquiv S, fun y ↦ ?_,
      (SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff S).mpr hStrong⟩
    rw [SkewLeftBrace.Opposite.mem_subbraceEquiv, hS]
  · rintro ⟨T, hT, hStrong⟩
    refine ⟨SkewLeftBrace.Opposite.subbraceEquiv.symm T, fun x ↦ ?_, ?_⟩
    · have h1 : (SkewLeftBrace.Opposite.subbraceEquiv
          (SkewLeftBrace.Opposite.subbraceEquiv.symm T)) = T :=
        SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply T
      have hx : SkewLeftBrace.Opposite.op x ∈ T ↔
          x ∈ SkewLeftBrace.Opposite.subbraceEquiv.symm T := by
        have hmem := SkewLeftBrace.Opposite.mem_subbraceEquiv
          (SkewLeftBrace.Opposite.subbraceEquiv.symm T) (SkewLeftBrace.Opposite.op x)
        rw [h1] at hmem
        exact hmem
      rw [← hx, hT]
    · rw [← SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff,
        SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply]
      exact hStrong

/-- For $\psi \in \mathrm{Ab}(G)$ and a subgroup $H \le (G, \cdot)$, the following are equivalent:
$H$ gives a strong left ideal of $(G, \circ, \cdot)$, $H$ gives a strong left ideal of
$(G, \circ', \cdot)$, and $[G, \phi(H)] \le H$. -/
theorem bigCirc_tfae (H : Subgroup G) :
    List.TFAE
      [∃ S : SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)),
        (∀ x, x ∈ S ↔ x.val.val ∈ H) ∧ S.IsStrongLeftIdeal,
       ∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))),
        (∀ y, y ∈ T ↔ y.unop.val.val ∈ H) ∧ T.IsStrongLeftIdeal,
       commutatorPhiLe ψ H] := by
  tfae_have 1 ↔ 2 := isStrongLeftIdeal_swap_iff_opp ψ H
  tfae_have 1 ↔ 3 := isStrongLeftIdeal_swap_iff_commutatorPhiLe ψ H
  tfae_finish

/-- Under $[G, \phi(H)] \le H$, the subbrace `subbraceSwapOfCommutatorPhiLe ψ H hC` is a strong
left ideal of $(G, \circ, \cdot)$. -/
theorem isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe (H : Subgroup G)
    (hC : commutatorPhiLe ψ H) :
    (subbraceSwapOfCommutatorPhiLe ψ H hC).IsStrongLeftIdeal :=
  (isStrongLeftIdeal_swap_of_carrier ψ H _ (fun _ ↦ Iff.rfl)).mpr
    ⟨fun g h hh ↦ hC (ψ.phi g) h hh, fun g h hh ↦ hC (ψ g) h hh⟩

/-- Under $[G, \phi(H)] \le H$, the corresponding subbrace of the opposite skew left brace
$(G, \circ', \cdot)$ is a strong left ideal. -/
theorem isStrongLeftIdeal_opp_subbraceSwapOfCommutatorPhiLe (H : Subgroup G)
    (hC : commutatorPhiLe ψ H) :
    (SkewLeftBrace.Opposite.subbraceEquiv
      (subbraceSwapOfCommutatorPhiLe ψ H hC)).IsStrongLeftIdeal :=
  (SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff _).mpr
    (isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ H hC)

/-- Under $[G, \phi(H)] \le H$, the quotient $(G, \cdot, G/H, \circ, \odot)$ with left translation
$g \odot xH = gxH$ is a skew bracoid. -/
@[instance_reducible] def bigCircBracoid (H : Subgroup G) (hC : commutatorPhiLe ψ H) :
    SkewBracoid (BiSkewBrace.Swap (BiSkew ψ))
      (SkewBracoid.StrongLeftIdealQuotient (subbraceSwapOfCommutatorPhiLe ψ H hC)
        (isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ H hC)) :=
  inferInstance

/-- Under $[G, \phi(H)] \le H$, the opposite quotient $(G, \cdot, G/H, \circ', \odot)$ with left
translation $g \odot xH = gxH$ is a skew bracoid. -/
@[instance_reducible] def bigCircOppBracoid (H : Subgroup G) (hC : commutatorPhiLe ψ H) :
    SkewBracoid (SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ)))
      (SkewBracoid.StrongLeftIdealQuotient
        (SkewLeftBrace.Opposite.subbraceEquiv (subbraceSwapOfCommutatorPhiLe ψ H hC))
        (isStrongLeftIdeal_opp_subbraceSwapOfCommutatorPhiLe ψ H hC)) :=
  inferInstance

/-- Under $[G, \phi(H)] \le H$, left $(G, \circ)$-cosets and left $(G, \cdot)$-cosets of $H$
coincide: $y \circ H = y H$ for all $y \in G$. -/
theorem circle_coset_eq_dot_coset (H : Subgroup G) (hC : commutatorPhiLe ψ H) (y : G) :
    {z : G | ∃ h ∈ H, z = ψ.circleMul y h} = {z : G | ∃ h ∈ H, z = y * h} := by
  let S := subbraceSwapOfCommutatorPhiLe ψ H hC
  let hS := isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ H hC
  let yS : BiSkewBrace.Swap (BiSkew ψ) := BiSkewBrace.Swap.of (BiSkew.of y)
  ext z
  let zS : BiSkewBrace.Swap (BiSkew ψ) := BiSkewBrace.Swap.of (BiSkew.of z)
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hadd : -yS + zS ∈ S := by
      change BiSkewBrace.Swap.of (BiSkew.of (ψ.circleMul (ψ.circleInv y) (ψ.circleMul y h))) ∈ S
      rw [← ψ.circleMul_assoc, ψ.circleInv_circleMul, ψ.one_circleMul]
      exact hh
    have hmul : yS⁻¹ * zS ∈ S :=
      (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mpr hadd
    rw [mem_subbraceSwapOfCommutatorPhiLe] at hmul
    change y⁻¹ * ψ.circleMul y h ∈ H at hmul
    exact ⟨y⁻¹ * ψ.circleMul y h, hmul, by group⟩
  · rintro ⟨h, hh, rfl⟩
    have hmul : yS⁻¹ * zS ∈ S := by
      rw [mem_subbraceSwapOfCommutatorPhiLe]
      change y⁻¹ * (y * h) ∈ H
      simpa only [inv_mul_cancel_left] using hh
    have hadd : -yS + zS ∈ S :=
      (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mp hmul
    rw [mem_subbraceSwapOfCommutatorPhiLe] at hadd
    change ψ.circleMul (ψ.circleInv y) (y * h) ∈ H at hadd
    refine ⟨ψ.circleMul (ψ.circleInv y) (y * h), hadd, ?_⟩
    rw [← ψ.circleMul_assoc, ψ.circleMul_circleInv, ψ.one_circleMul]

/-- If $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, then $H$ is a two-sided ideal of
$(G, \circ, \cdot)$ (`BiSkewBrace.Swap (BiSkew ψ)`). -/
theorem isIdeal_swap_of_commutatorPhiLe_of_normal (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (hN : H.Normal) :
    (subbraceSwapOfCommutatorPhiLe ψ H hC).IsIdeal := by
  refine ⟨isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ H hC, ⟨fun n hn g ↦ ?_⟩⟩
  rw [SkewLeftBrace.Subbrace.mem_toSubgroup, mem_subbraceSwapOfCommutatorPhiLe] at hn ⊢
  exact hN.conj_mem n.val.val hn g.val.val

/-- Under $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, the quotient bracoid
$(G, \cdot, G/H, \circ, \odot)$ has action kernel `H` (and is not reduced when $H \ne \bot$). -/
theorem actionKer_bigCircBracoid_of_normal (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (hN : H.Normal) :
    SkewBracoid.actionKer (BiSkewBrace.Swap (BiSkew ψ))
        (SkewBracoid.StrongLeftIdealQuotient (subbraceSwapOfCommutatorPhiLe ψ H hC)
          (isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ H hC)) =
      (subbraceSwapOfCommutatorPhiLe ψ H hC).toSubgroup :=
  SkewBracoid.StrongLeftIdealQuotient.actionKer_eq_toSubgroup_of_isIdeal
    (isIdeal_swap_of_commutatorPhiLe_of_normal ψ H hC hN)

/-- Under $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, the quotient
$(G/H, \circ, \cdot)$ is a skew left brace via `SkewLeftBrace.instSkewLeftBraceQuotient`. -/
@[instance_reducible] def quotientSwapBrace (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (hN : H.Normal) :
    SkewLeftBrace ((BiSkewBrace.Swap (BiSkew ψ)) ⧸
      (SkewLeftBrace.Ideal.ofSubbrace (subbraceSwapOfCommutatorPhiLe ψ H hC)
        (isIdeal_swap_of_commutatorPhiLe_of_normal ψ H hC hN)).toAddSubgroup) :=
  inferInstance

end BigCirc

section Examples

variable {G : Type*} [Group G] (ψ : AbelianMap G G)

/-- For $H = \ker \psi$, the image $\phi(H)$ equals $\ker \psi$. -/
theorem phi_image_ker_eq :
    (ψ.phi '' (ψ.toMonoidHom.ker : Set G)) = (ψ.toMonoidHom.ker : Set G) := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    change ψ (ψ.phi h) = 1
    rw [ψ.phi_apply, map_mul, map_inv, show ψ h = 1 from hh, inv_one, one_mul, map_one]
  · intro hx
    refine ⟨x, hx, ?_⟩
    rw [ψ.phi_apply, map_inv, show ψ x = 1 from hx, inv_one, mul_one]

/-- Since $\mathrm{fix}(\psi) = \ker \phi$, the group homomorphism $\phi : (G, \circ) \to
(G, \cdot)$ induces an additive group isomorphism $G / \mathrm{fix}(\psi) \simeq_+ \phi(G) \le
(G, \cdot)$. -/
noncomputable def phiRangeAddEquiv :
    SkewBracoid.StrongLeftIdealQuotient
        (subbraceSwapOfCommutatorPhiLe ψ ψ.fixedSubgroup (commutatorPhiLe_fixedSubgroup ψ))
        (isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ ψ.fixedSubgroup
          (commutatorPhiLe_fixedSubgroup ψ)) ≃+
      Additive (phiHom ψ).range := by
  let S := subbraceSwapOfCommutatorPhiLe ψ ψ.fixedSubgroup (commutatorPhiLe_fixedSubgroup ψ)
  let hS := isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ ψ.fixedSubgroup
    (commutatorPhiLe_fixedSubgroup ψ)
  have hker : ∀ x : BiSkewBrace.Swap (BiSkew ψ), x ∈ S ↔ x.val ∈ (phiHom ψ).ker := by
    intro x
    rw [mem_subbraceSwapOfCommutatorPhiLe, mem_ker_phiHom]
  refine
    { toFun := fun q ↦ Quotient.liftOn q.toQuot
        (fun x ↦ Additive.ofMul ⟨phiHom ψ x.val, x.val, rfl⟩)
        fun x y hrel ↦ by
          apply Additive.toMul.injective
          apply Subtype.ext
          have hxy : -x + y ∈ S := QuotientAddGroup.leftRel_apply.mp hrel
          rw [hker] at hxy
          change phiHom ψ ((-x + y).val) = 1 at hxy
          have hmul : (-x + y).val = x.val⁻¹ * y.val := rfl
          rw [hmul, map_mul, map_inv, inv_mul_eq_one] at hxy
          exact hxy
      invFun := fun y ↦ SkewBracoid.StrongLeftIdealQuotient.mk S hS
        (BiSkewBrace.Swap.of (Classical.choose (Additive.toMul y).2))
      left_inv := fun q ↦ ?_
      right_inv := fun y ↦ ?_
      map_add' := fun q₁ q₂ ↦ ?_ }
  · obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q
    rw [SkewBracoid.StrongLeftIdealQuotient.mk_eq_iff, hker]
    have hch : phiHom ψ (Classical.choose (⟨phiHom ψ x.val, x.val, rfl⟩ : (phiHom ψ).range).2) =
        phiHom ψ x.val :=
      Classical.choose_spec (⟨phiHom ψ x.val, x.val, rfl⟩ : (phiHom ψ).range).2
    let w : BiSkew ψ := Classical.choose
      (⟨phiHom ψ x.val, ⟨x.val, rfl⟩⟩ : (phiHom ψ).range).2
    change phiHom ψ (-(BiSkewBrace.Swap.of w) + x).val = 1
    have hmul : (-(BiSkewBrace.Swap.of w) + x).val = w⁻¹ * x.val := rfl
    rw [hmul, map_mul, map_inv, hch, inv_mul_cancel]
  · apply Additive.toMul.injective
    ext1
    exact Classical.choose_spec (Additive.toMul y).2
  · obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q₁
    obtain ⟨y, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q₂
    apply Additive.toMul.injective
    ext1
    change phiHom ψ (x + y).val = phiHom ψ x.val * phiHom ψ y.val
    exact (phiHom ψ).map_mul x.val y.val

/-- Product identity $\phi(g x) = g \cdot \phi(x) \cdot \psi(g^{-1})$, showing that $\phi(g x)$
depends on $x$ only through $\phi(x)$. -/
theorem phi_mul_eq_mul_phi_mul_psi_inv (g x : G) :
    ψ.phi (g * x) = g * ψ.phi x * ψ g⁻¹ := by
  rw [ψ.phi_apply, ψ.phi_apply, mul_inv_rev, map_mul]
  group

/-- Closure of `phiHom ψ` range under the action $y \mapsto g y \psi(g^{-1})$: if $y = \phi(x)$,
then $g y \psi(g^{-1}) = \phi(g x)$. -/
theorem mul_phi_mul_psi_inv_mem_range (g : G) {y : G} (hy : y ∈ (phiHom ψ).range) :
    g * y * ψ g⁻¹ ∈ (phiHom ψ).range := by
  obtain ⟨x, hx⟩ := hy
  refine ⟨BiSkew.of (g * x.val), ?_⟩
  change ψ.phi (g * x.val) = g * y * ψ g⁻¹
  rw [phi_mul_eq_mul_phi_mul_psi_inv, show ψ.phi x.val = y from hx]

/-- Skew bracoid structure $(G, \cdot, \phi(G), \cdot, \odot)$ on the image $\phi(G) \le
(G, \cdot)$, with action $g \odot \phi(x) = \phi(g x) = g \phi(x) \psi(g^{-1})$. -/
@[instance_reducible] def phiRangeBracoid :
    SkewBracoid G (Additive (phiHom ψ).range) where
  smul g y := Additive.ofMul ⟨g * ((Additive.toMul y : (phiHom ψ).range) : G) * ψ g⁻¹,
    mul_phi_mul_psi_inv_mem_range ψ g (Additive.toMul y).2⟩
  one_smul y := by
    apply Additive.toMul.injective; ext1
    change 1 * ((Additive.toMul y : (phiHom ψ).range) : G) * ψ 1⁻¹ =
      ((Additive.toMul y : (phiHom ψ).range) : G)
    simp only [one_mul, inv_one, map_one, mul_one]
  mul_smul g h y := by
    apply Additive.toMul.injective; ext1
    change (g * h) * ((Additive.toMul y : (phiHom ψ).range) : G) * ψ (g * h)⁻¹ =
      g * (h * ((Additive.toMul y : (phiHom ψ).range) : G) * ψ h⁻¹) * ψ g⁻¹
    rw [mul_inv_rev, map_mul]
    group
  isPretransitive := @MulAction.IsPretransitive.mk G (Additive (phiHom ψ).range)
    ⟨fun g y ↦ Additive.ofMul ⟨g * ((Additive.toMul y : (phiHom ψ).range) : G) * ψ g⁻¹,
      mul_phi_mul_psi_inv_mem_range ψ g (Additive.toMul y).2⟩⟩
    fun y₁ y₂ ↦ by
      obtain ⟨x₁, hx₁⟩ := (Additive.toMul y₁).2
      obtain ⟨x₂, hx₂⟩ := (Additive.toMul y₂).2
      refine ⟨x₂.val * x₁.val⁻¹, ?_⟩
      apply Additive.toMul.injective; ext1
      change (x₂.val * x₁.val⁻¹) * ((Additive.toMul y₁ : (phiHom ψ).range) : G) *
          ψ (x₂.val * x₁.val⁻¹)⁻¹ =
        ((Additive.toMul y₂ : (phiHom ψ).range) : G)
      have h1 : ((Additive.toMul y₁ : (phiHom ψ).range) : G) = ψ.phi x₁.val := hx₁.symm
      have h2 : ((Additive.toMul y₂ : (phiHom ψ).range) : G) = ψ.phi x₂.val := hx₂.symm
      rw [h1, h2, ← phi_mul_eq_mul_phi_mul_psi_inv, inv_mul_cancel_right]
  smul_add g η μ := by
    apply Additive.toMul.injective; ext1
    let a : G := (Additive.toMul η : (phiHom ψ).range)
    let b : G := (Additive.toMul μ : (phiHom ψ).range)
    change g * (a * b) * ψ g⁻¹ =
      (g * a * ψ g⁻¹) / (g * 1 * ψ g⁻¹) * (g * b * ψ g⁻¹)
    rw [div_eq_mul_inv, mul_one, mul_inv_rev]
    group

/-- Action formula on `phiRangeBracoid`: $g \odot \phi(x) = \phi(g x)$. -/
theorem phiRangeBracoid_smul_phi (g x : G) :
    let _ := phiRangeBracoid ψ
    g • Additive.ofMul (⟨ψ.phi x, ⟨BiSkew.of x, rfl⟩⟩ : (phiHom ψ).range) =
      Additive.ofMul ⟨ψ.phi (g * x), ⟨BiSkew.of (g * x), rfl⟩⟩ := by
  apply Additive.toMul.injective; ext1
  change g * ψ.phi x * ψ g⁻¹ = ψ.phi (g * x)
  exact (phi_mul_eq_mul_phi_mul_psi_inv ψ g x).symm

/-- The additive isomorphism `phiRangeAddEquiv ψ` intertwines the quotient bracoid action on
$G / \mathrm{fix}(\psi)$ with the action $g \odot \phi(x) = \phi(g x)$ on `phiRangeBracoid ψ`. -/
theorem phiRangeAddEquiv_smul (g : G)
    (q : SkewBracoid.StrongLeftIdealQuotient
        (subbraceSwapOfCommutatorPhiLe ψ ψ.fixedSubgroup (commutatorPhiLe_fixedSubgroup ψ))
        (isStrongLeftIdeal_subbraceSwapOfCommutatorPhiLe ψ ψ.fixedSubgroup
          (commutatorPhiLe_fixedSubgroup ψ))) :
    let _ := phiRangeBracoid ψ
    g • phiRangeAddEquiv ψ q =
      phiRangeAddEquiv ψ ((BiSkewBrace.Swap.of (BiSkew.of g : BiSkew ψ)) • q) := by
  obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q
  apply Additive.toMul.injective
  ext1
  change g * ψ.phi x.val.val * ψ g⁻¹ = ψ.phi (g * x.val.val)
  exact (phi_mul_eq_mul_phi_mul_psi_inv ψ g x.val.val).symm

/-- The fixed-point subgroup $\mathrm{fix}(\psi)$ is normal in $(G, \cdot)$ if and only if
$\mathrm{fix}(\psi) \le Z(G)$. -/
theorem normal_fixedSubgroup_iff_le_center :
    ψ.fixedSubgroup.Normal ↔ ψ.fixedSubgroup ≤ Subgroup.center G := by
  constructor
  · intro hN h hh
    rw [Subgroup.mem_center_iff]
    intro g
    have hc := hN.conj_mem h hh g
    rw [mem_fixedSubgroup, ψ.map_conj, (mem_fixedSubgroup ψ).mp hh] at hc
    exact (eq_mul_inv_iff_mul_eq.mp hc).symm
  · intro hZ
    refine ⟨fun h hh g ↦ ?_⟩
    have hg : g * h = h * g := Subgroup.mem_center_iff.mp (hZ hh) g
    have heq : h = g * h * g⁻¹ := by rw [hg, mul_inv_cancel_right]
    exact heq ▸ hh

/-- Subgroup $\widehat{H} = \{h \in G \mid \phi(h) \in Z(G)\}$ of elements sent by $\phi$ into
the center of $G$. -/
def centerPullbackSubgroup (ψ : AbelianMap G G) : Subgroup G where
  carrier := {h : G | ψ.phi h ∈ Subgroup.center G}
  one_mem' := by simp only [Set.mem_ofPred_eq, ψ.phi_one, Subgroup.one_mem]
  mul_mem' {a b} ha hb := by
    change ψ.phi (a * b) ∈ Subgroup.center G
    have hphi : ψ.phi (a * b) = ψ.phi b * ψ.phi a := by
      calc
        ψ.phi (a * b) = a * b * ψ (a * b)⁻¹ := ψ.phi_apply (a * b)
        _ = a * (b * ψ b⁻¹) * ψ a⁻¹ := by rw [mul_inv_rev, map_mul]; group
        _ = a * ψ.phi b * ψ a⁻¹ := by rw [← ψ.phi_apply]
        _ = ψ.phi b * a * ψ a⁻¹ := by rw [Subgroup.mem_center_iff.mp hb a]
        _ = ψ.phi b * ψ.phi a := by rw [mul_assoc, ← ψ.phi_apply]
    rw [hphi]
    exact (Subgroup.center G).mul_mem hb ha
  inv_mem' {a} ha := by
    change ψ.phi a⁻¹ ∈ Subgroup.center G
    have hphi : ψ.phi a⁻¹ = (ψ.phi a)⁻¹ := by
      have ha_eq : a = ψ.phi a * ψ a := (ψ.phi_mul_psi a).symm
      calc
        ψ.phi a⁻¹ = a⁻¹ * ψ a := by rw [ψ.phi_apply, inv_inv]
        _ = (ψ.phi a * ψ a)⁻¹ * ψ a := by rw [← ha_eq]
        _ = (ψ a)⁻¹ * (ψ.phi a)⁻¹ * ψ a := by rw [mul_inv_rev]
        _ = (ψ.phi a)⁻¹ * (ψ a)⁻¹ * ψ a := by
          rw [← Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem ha) (ψ a)⁻¹]
        _ = (ψ.phi a)⁻¹ := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hphi]
    exact (Subgroup.center G).inv_mem ha

@[simp, grind =]
theorem mem_centerPullbackSubgroup (h : G) :
    h ∈ centerPullbackSubgroup ψ ↔ ψ.phi h ∈ Subgroup.center G := Iff.rfl

/-- Every fixed point of $\psi$ lies in `centerPullbackSubgroup ψ`, i.e.,
$\mathrm{fix}(\psi) \le \widehat{H}$. -/
theorem fixedSubgroup_le_centerPullbackSubgroup :
    ψ.fixedSubgroup ≤ centerPullbackSubgroup ψ := by
  intro h hh
  rw [mem_centerPullbackSubgroup, (ψ.phi_eq_one_iff h).mpr ((mem_fixedSubgroup ψ).mp hh)]
  exact (Subgroup.center G).one_mem

/-- The subgroup $\widehat{H} = \{h \in G \mid \phi(h) \in Z(G)\}$ satisfies
$[G, \phi(\widehat{H})] \le \widehat{H}$, hence defines a strong left ideal of
$(G, \circ, \cdot)$. -/
theorem commutatorPhiLe_centerPullbackSubgroup :
    commutatorPhiLe ψ (centerPullbackSubgroup ψ) := by
  intro g h hh
  rw [mem_centerPullbackSubgroup] at hh
  have hc : g * ψ.phi h = ψ.phi h * g := Subgroup.mem_center_iff.mp hh g
  have heq : g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ = 1 := by
    rw [hc]; group
  rw [heq]
  exact (centerPullbackSubgroup ψ).one_mem

/-- Abelian endomorphism $\psi : D_4 \to D_4$ on the dihedral group of order $8$ sending
$r \mapsto r s$ and $s \mapsto 1$. -/
def d4AbelianMap : AbelianMap (DihedralGroup 4) (DihedralGroup 4) where
  toFun
    | DihedralGroup.r i => if (i.val % 2 = 0) then 1 else DihedralGroup.sr 3
    | DihedralGroup.sr i => if (i.val % 2 = 0) then 1 else DihedralGroup.sr 3
  map_one' := rfl
  map_mul' x y := by revert x y; decide
  comm' x y := by revert x y; decide

/-- On $D_4$, `d4AbelianMap` maps the rotation generator $r$ to $r s$. -/
theorem d4AbelianMap_r_one :
    d4AbelianMap (DihedralGroup.r 1) = DihedralGroup.r 1 * DihedralGroup.sr 0 := by decide

/-- On $D_4$, `d4AbelianMap` maps the reflection generator $s$ to $1$. -/
theorem d4AbelianMap_sr_zero :
    d4AbelianMap (DihedralGroup.sr 0) = 1 := by decide

/-- The kernel of `d4AbelianMap` on $D_4$ is $\langle r^2, s \rangle$. -/
theorem d4AbelianMap_ker_eq :
    d4AbelianMap.toMonoidHom.ker =
      Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 0} := by
  apply le_antisymm
  · intro x hx
    have hcases : x = 1 ∨ x = DihedralGroup.r 2 ∨ x = DihedralGroup.sr 0 ∨
        x = DihedralGroup.r 2 * DihedralGroup.sr 0 := by
      rw [MonoidHom.mem_ker] at hx
      revert x hx; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> (rw [SetLike.mem_coe, MonoidHom.mem_ker]; decide)

/-- The fixed-point subgroup of `d4AbelianMap` on $D_4$ is $\langle r s \rangle$. -/
theorem d4AbelianMap_fixedSubgroup_eq :
    d4AbelianMap.fixedSubgroup = Subgroup.closure {DihedralGroup.r 1 * DihedralGroup.sr 0} := by
  apply le_antisymm
  · intro x hx
    have hcases : x = 1 ∨ x = DihedralGroup.r 1 * DihedralGroup.sr 0 := by
      rw [mem_fixedSubgroup] at hx
      revert x hx; decide
    rcases hcases with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)
  · rw [Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_fixedSubgroup]
    decide

/-- The center-pullback subgroup $\widehat{H}$ of `d4AbelianMap` on $D_4$ is
$\langle r^2, r s \rangle$. -/
theorem d4AbelianMap_centerPullbackSubgroup_eq :
    centerPullbackSubgroup d4AbelianMap =
      Subgroup.closure {DihedralGroup.r 2, DihedralGroup.r 1 * DihedralGroup.sr 0} := by
  apply le_antisymm
  · intro x hx
    rw [mem_centerPullbackSubgroup, Subgroup.mem_center_iff] at hx
    have h1 := hx (DihedralGroup.r 1)
    have h2 := hx (DihedralGroup.sr 0)
    have hcases : x = 1 ∨ x = DihedralGroup.r 2 ∨
        x = DihedralGroup.r 1 * DihedralGroup.sr 0 ∨
        x = DihedralGroup.r 2 * (DihedralGroup.r 1 * DihedralGroup.sr 0) := by
      revert x h1 h2; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;>
      (rw [SetLike.mem_coe, mem_centerPullbackSubgroup, Subgroup.mem_center_iff]; decide)

/-- If $H_1 \le \mathrm{fix}(\psi)$ and $H = \ker(\psi) \sqcup H_1$, then
$\phi(H) = \ker(\psi)$. -/
theorem phi_image_ker_sup_eq_ker {H₁ : Subgroup G} (hH₁ : H₁ ≤ ψ.fixedSubgroup) :
    (ψ.phi '' ((ψ.toMonoidHom.ker ⊔ H₁ : Subgroup G) : Set G)) =
      (ψ.toMonoidHom.ker : Set G) := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hN : ψ.toMonoidHom.ker.Normal := MonoidHom.normal_ker ψ.toMonoidHom
    obtain ⟨k, hk, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hh
    have hphi_a : ψ.phi a = 1 :=
      (ψ.phi_eq_one_iff a).mpr ((mem_fixedSubgroup ψ).mp (hH₁ ha))
    have hk_val : ψ k = 1 := hk
    have hphi_ka : ψ.phi (k * a) = k := by
      calc
        ψ.phi (k * a) = k * a * (ψ a⁻¹ * ψ k⁻¹) := by rw [ψ.phi_apply, mul_inv_rev, map_mul]
        _ = k * (a * ψ a⁻¹) * (ψ k)⁻¹ := by rw [map_inv ψ k]; group
        _ = k * ψ.phi a * 1⁻¹ := by rw [← ψ.phi_apply, hk_val]
        _ = k := by rw [hphi_a, inv_one, mul_one, mul_one]
    rw [hphi_ka]
    exact hk
  · intro hx
    refine ⟨x, Subgroup.mem_sup_left hx, ?_⟩
    rw [ψ.phi_apply, map_inv, show ψ x = 1 from hx, inv_one, mul_one]

/-- If $H_1 \le \mathrm{fix}(\psi)$ and $H = \ker(\psi) \sqcup H_1$, then
$[G, \phi(H)] \le H$. -/
theorem commutatorPhiLe_ker_sup_of_le_fixedSubgroup {H₁ : Subgroup G}
    (hH₁ : H₁ ≤ ψ.fixedSubgroup) :
    commutatorPhiLe ψ (ψ.toMonoidHom.ker ⊔ H₁) := by
  intro g h hh
  have hphi_mem : ψ.phi h ∈ (ψ.toMonoidHom.ker : Set G) := by
    rw [← phi_image_ker_sup_eq_ker ψ hH₁]
    exact ⟨h, hh, rfl⟩
  have hN : ψ.toMonoidHom.ker.Normal := MonoidHom.normal_ker ψ.toMonoidHom
  exact Subgroup.mem_sup_left
    (ψ.toMonoidHom.ker.mul_mem (hN.conj_mem _ hphi_mem g) (ψ.toMonoidHom.ker.inv_mem hphi_mem))

/-- Inversion automorphism on `Multiplicative (ZMod n)`. -/
def invMulAut (n : ℕ) : MulAut (Multiplicative (ZMod n)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' a b := by rw [mul_inv_rev, mul_comm]

/-- Action homomorphism $(\mathbb{Z}_2 \times \mathbb{Z}_2) \to \mathrm{Aut}(\mathbb{Z}_n)$ for the
semidirect product $\mathbb{Z}_n \rtimes (\mathbb{Z}_2 \times \mathbb{Z}_2)$ in which both
generators $(1, 0)$ and $(0, 1)$ invert $\mathbb{Z}_n$ and $(1, 1)$ acts trivially. -/
def semidirectMulHom (n : ℕ) :
    (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* MulAut (Multiplicative (ZMod n)) where
  toFun p :=
    if Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2 = 0 then
      MulEquiv.refl _
    else
      invMulAut n
  map_one' := by
    ext x
    change (if (0 : ZMod 2) + 0 = 0 then MulEquiv.refl _ else invMulAut n) x = x
    simp
  map_mul' p q := by
    ext x
    change (if (Multiplicative.toAdd p.1 + Multiplicative.toAdd q.1) +
        (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2) = 0 then
        MulEquiv.refl _ else invMulAut n) x =
      (if Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2 = 0 then
        MulEquiv.refl _ else invMulAut n)
        ((if Multiplicative.toAdd q.1 + Multiplicative.toAdd q.2 = 0 then
          MulEquiv.refl _ else invMulAut n) x)
    set a := Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2
    set b := Multiplicative.toAdd q.1 + Multiplicative.toAdd q.2
    have hsum : (Multiplicative.toAdd p.1 + Multiplicative.toAdd q.1) +
        (Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2) = a + b := by
      simp only [a, b]; abel
    rw [hsum]
    have z2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases z2 a with ha | ha <;> rcases z2 b with hb | hb <;>
      simp [ha, hb, h11, invMulAut]

/-- The abelian endomorphism $\psi(x^i, (y^j, z^k)) = (1, (y^j, z^k))$ on
$G = \mathbb{Z}_n \rtimes (\mathbb{Z}_2 \times \mathbb{Z}_2)$ (where $y, z$ both invert $x$,
and $y z$ fixes $x$). -/
def semidirectAbelianMap (n : ℕ) :
    AbelianMap (Multiplicative (ZMod n) ⋊[semidirectMulHom n]
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (Multiplicative (ZMod n) ⋊[semidirectMulHom n]
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) where
  toFun g := SemidirectProduct.inr g.right
  map_one' := rfl
  map_mul' g h := by
    change SemidirectProduct.inr (φ := semidirectMulHom n) (g.right * h.right) =
      SemidirectProduct.inr g.right * SemidirectProduct.inr h.right
    rw [map_mul]
  comm' g h := by
    rw [← map_mul, ← map_mul, mul_comm g.right h.right]

/-- The generator $y = \mathrm{inr}(1, 0)$ is fixed by `semidirectAbelianMap n`. -/
theorem semidirectAbelianMap_fixedSubgroup_y (n : ℕ) :
    SemidirectProduct.inr (φ := semidirectMulHom n)
        (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)) ∈
      (semidirectAbelianMap n).fixedSubgroup := rfl

/-- The generator $z = \mathrm{inr}(0, 1)$ is fixed by `semidirectAbelianMap n`. -/
theorem semidirectAbelianMap_fixedSubgroup_z (n : ℕ) :
    SemidirectProduct.inr (φ := semidirectMulHom n)
        (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) ∈
      (semidirectAbelianMap n).fixedSubgroup := rfl

/-- The product $y z = \mathrm{inr}(1, 1)$ is fixed by `semidirectAbelianMap n`. -/
theorem semidirectAbelianMap_fixedSubgroup_yz (n : ℕ) :
    SemidirectProduct.inr (φ := semidirectMulHom n)
        (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) ∈
      (semidirectAbelianMap n).fixedSubgroup := rfl

/-- For every $g \in \mathbb{Z}_2 \times \mathbb{Z}_2$, the subgroup
$\ker(\psi) \sqcup \langle \mathrm{inr}(g) \rangle$ satisfies $[G, \phi(H)] \le H$. -/
theorem semidirectAbelianMap_commutatorPhiLe_sup (n : ℕ)
    (g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    commutatorPhiLe (semidirectAbelianMap n)
      ((semidirectAbelianMap n).toMonoidHom.ker ⊔
        Subgroup.closure {SemidirectProduct.inr (φ := semidirectMulHom n) g}) := by
  apply commutatorPhiLe_ker_sup_of_le_fixedSubgroup
  rw [Subgroup.closure_le, Set.singleton_subset_iff]
  rfl

/-- On $\mathbb{Z}_n \rtimes (\mathbb{Z}_2 \times \mathbb{Z}_2)$, the kernel of
`semidirectAbelianMap n` is generated by $x = \mathrm{inl}(1)$. -/
theorem semidirectAbelianMap_ker_eq (n : ℕ) :
    (semidirectAbelianMap n).toMonoidHom.ker =
      Subgroup.closure
        {SemidirectProduct.inl (φ := semidirectMulHom n) (Multiplicative.ofAdd (1 : ZMod n))} := by
  apply le_antisymm
  · intro g hg
    have hgr : SemidirectProduct.inr (φ := semidirectMulHom n) g.right = 1 := hg
    have hright : g.right = 1 := congrArg SemidirectProduct.right hgr
    have hg_eq : g = SemidirectProduct.inl (φ := semidirectMulHom n) g.left :=
      SemidirectProduct.ext rfl hright
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k • (1 : ZMod n) = Multiplicative.toAdd g.left := by
      cases n with
      | zero => exact ⟨Multiplicative.toAdd g.left, zsmul_one _⟩
      | succ m =>
        refine ⟨(Multiplicative.toAdd g.left).val, ?_⟩
        rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hpow : (SemidirectProduct.inl (φ := semidirectMulHom n)
        (Multiplicative.ofAdd (1 : ZMod n))) ^ k = g := by
      rw [← map_zpow, ← ofAdd_zsmul, hk, ofAdd_toAdd, ← hg_eq]
    rw [← hpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) k
  · rw [Subgroup.closure_le, Set.singleton_subset_iff]
    rfl

/-- On $\mathbb{Z}_n \rtimes (\mathbb{Z}_2 \times \mathbb{Z}_2)$, the fixed-point subgroup of
`semidirectAbelianMap n` is generated by $y = \mathrm{inr}(1, 0)$ and $z = \mathrm{inr}(0, 1)$. -/
theorem semidirectAbelianMap_fixedSubgroup_eq (n : ℕ) :
    (semidirectAbelianMap n).fixedSubgroup =
      Subgroup.closure
        {SemidirectProduct.inr (φ := semidirectMulHom n)
          (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)),
         SemidirectProduct.inr (φ := semidirectMulHom n)
          (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))} := by
  let y := SemidirectProduct.inr (φ := semidirectMulHom n)
    (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2))
  let z := SemidirectProduct.inr (φ := semidirectMulHom n)
    (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))
  apply le_antisymm
  · intro g hg
    have hg_eq : SemidirectProduct.inr (φ := semidirectMulHom n) g.right = g := hg
    rw [← hg_eq]
    have z2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have hp1 : g.right.1 = Multiplicative.ofAdd (0 : ZMod 2) ∨
        g.right.1 = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases z2 (Multiplicative.toAdd g.right.1) with h | h
      · left; exact congrArg Multiplicative.ofAdd h
      · right; exact congrArg Multiplicative.ofAdd h
    have hp2 : g.right.2 = Multiplicative.ofAdd (0 : ZMod 2) ∨
        g.right.2 = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases z2 (Multiplicative.toAdd g.right.2) with h | h
      · left; exact congrArg Multiplicative.ofAdd h
      · right; exact congrArg Multiplicative.ofAdd h
    have hpair : g.right = (g.right.1, g.right.2) := rfl
    rw [hpair]
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> rw [h1, h2]
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have hyz : SemidirectProduct.inr (φ := semidirectMulHom n)
          (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) = y * z := by
        rw [← map_mul]
        rfl
      rw [hyz]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> rfl

/-- For any odd $n$, the center-pullback subgroup $\widehat{H}$ of `semidirectAbelianMap n`
coincides with its fixed-point subgroup $\mathrm{fix}(\psi)$. -/
theorem semidirectAbelianMap_centerPullback_eq_of_odd {n : ℕ} (hn : Odd n) :
    centerPullbackSubgroup (semidirectAbelianMap n) =
      (semidirectAbelianMap n).fixedSubgroup := by
  apply le_antisymm _ (fixedSubgroup_le_centerPullbackSubgroup (semidirectAbelianMap n))
  intro g hg
  rw [mem_centerPullbackSubgroup] at hg
  have hphi : (semidirectAbelianMap n).phi g =
      SemidirectProduct.inl (φ := semidirectMulHom n) g.left := by
    rw [AbelianMap.phi_apply]
    refine SemidirectProduct.ext ?_ ?_
    · change (g * SemidirectProduct.inr (φ := semidirectMulHom n) (g⁻¹).right).left = g.left
      rw [SemidirectProduct.mul_left]
      change g.left * semidirectMulHom n g.right 1 = g.left
      rw [map_one, mul_one]
    · change (g * SemidirectProduct.inr (φ := semidirectMulHom n) (g⁻¹).right).right = 1
      rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      exact mul_inv_cancel g.right
  rw [hphi] at hg
  let y := SemidirectProduct.inr (φ := semidirectMulHom n)
    (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2))
  have hcomm := congrArg SemidirectProduct.left (Subgroup.mem_center_iff.mp hg y)
  have hlhs : (y * SemidirectProduct.inl (φ := semidirectMulHom n) g.left).left = (g.left)⁻¹ := by
    rw [SemidirectProduct.mul_left]
    change 1 * semidirectMulHom n _ g.left = (g.left)⁻¹
    rw [one_mul]
    rfl
  have hrhs : (SemidirectProduct.inl (φ := semidirectMulHom n) g.left * y).left = g.left := by
    rw [SemidirectProduct.mul_left]
    change g.left * semidirectMulHom n 1 1 = g.left
    rw [map_one, mul_one]
  rw [hlhs, hrhs] at hcomm
  let a : ZMod n := Multiplicative.toAdd g.left
  have hneg : -a = a := congrArg Multiplicative.toAdd hcomm
  have haa : a + a = 0 := by
    calc
      a + a = -a + a := by rw [hneg]
      _ = 0 := neg_add_cancel a
  obtain ⟨k, rfl⟩ := hn
  have h0 : (2 * (k : ZMod (2 * k + 1)) + 1) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_self (2 * k + 1)
  have ha0 : a = 0 := by
    calc
      a = (2 * (k : ZMod (2 * k + 1)) + 1) * a - (k : ZMod (2 * k + 1)) * (a + a) := by ring
      _ = 0 * a - (k : ZMod (2 * k + 1)) * 0 := by rw [h0, haa]
      _ = 0 := by ring
  have hgl : g.left = 1 := congrArg Multiplicative.ofAdd ha0
  rw [mem_fixedSubgroup, ← (semidirectAbelianMap (2 * k + 1)).phi_eq_one_iff, hphi, hgl, map_one]

private theorem right_eq_one_or_of_mem_ker_sup {n : ℕ}
    {q₀ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)} (hq₀ : q₀ * q₀ = 1)
    {g : Multiplicative (ZMod n) ⋊[semidirectMulHom n]
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))}
    (hg : g ∈ (semidirectAbelianMap n).toMonoidHom.ker ⊔
      Subgroup.closure {SemidirectProduct.inr (φ := semidirectMulHom n) q₀}) :
    g.right = 1 ∨ g.right = q₀ := by
  let S : Subgroup (Multiplicative (ZMod n) ⋊[semidirectMulHom n]
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
    { carrier := {x | x.right = 1 ∨ x.right = q₀}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · left; rw [SemidirectProduct.mul_right, ha, hb, mul_one]
        · right; rw [SemidirectProduct.mul_right, ha, one_mul, hb]
        · right; rw [SemidirectProduct.mul_right, ha, hb, mul_one]
        · left; rw [SemidirectProduct.mul_right, ha, hb, hq₀]
      inv_mem' := by
        rintro a (ha | ha)
        · left; rw [SemidirectProduct.inv_right, ha, inv_one]
        · right; rw [SemidirectProduct.inv_right, ha, inv_eq_of_mul_eq_one_right hq₀] }
  have hle : (semidirectAbelianMap n).toMonoidHom.ker ⊔
      Subgroup.closure {SemidirectProduct.inr (φ := semidirectMulHom n) q₀} ≤ S := by
    refine sup_le ?_ ?_
    · intro k hk
      have hkr : SemidirectProduct.inr (φ := semidirectMulHom n) k.right = 1 := hk
      exact Or.inl (congrArg SemidirectProduct.right hkr)
    · rw [Subgroup.closure_le, Set.singleton_subset_iff]
      exact Or.inr rfl
  exact hle hg

/-- For any odd $n > 1$ (in particular $n = p q$ for primes $2 < p < q$), adjoining $\langle y
\rangle$, $\langle z \rangle$, and $\langle y z \rangle$ to $\ker(\psi)$ on
$\mathbb{Z}_n \rtimes (\mathbb{Z}_2 \times \mathbb{Z}_2)$ yields three pairwise distinct strong
left ideals of $(G, \circ, \cdot)$, none of which equals $\ker(\psi)$, $\mathrm{fix}(\psi)$, or
$\widehat{H}$. -/
theorem semidirectAbelianMap_three_ideals_distinct {n : ℕ} (hn1 : 1 < n) (hn : Odd n) :
    let ψ := semidirectAbelianMap n
    let y := SemidirectProduct.inr (φ := semidirectMulHom n)
      (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2))
    let z := SemidirectProduct.inr (φ := semidirectMulHom n)
      (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))
    let yz := SemidirectProduct.inr (φ := semidirectMulHom n)
      (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))
    let H_y := ψ.toMonoidHom.ker ⊔ Subgroup.closure {y}
    let H_z := ψ.toMonoidHom.ker ⊔ Subgroup.closure {z}
    let H_yz := ψ.toMonoidHom.ker ⊔ Subgroup.closure {yz}
    (H_y ≠ H_z ∧ H_y ≠ H_yz ∧ H_z ≠ H_yz) ∧
    (commutatorPhiLe ψ H_y ∧ commutatorPhiLe ψ H_z ∧ commutatorPhiLe ψ H_yz) ∧
    (H_y ≠ ψ.toMonoidHom.ker ∧ H_y ≠ ψ.fixedSubgroup ∧ H_y ≠ centerPullbackSubgroup ψ) ∧
    (H_z ≠ ψ.toMonoidHom.ker ∧ H_z ≠ ψ.fixedSubgroup ∧ H_z ≠ centerPullbackSubgroup ψ) ∧
    (H_yz ≠ ψ.toMonoidHom.ker ∧ H_yz ≠ ψ.fixedSubgroup ∧ H_yz ≠ centerPullbackSubgroup ψ) := by
  intro ψ y z yz H_y H_z H_yz
  have hnot : ∀ {q₁ q₀ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)},
      q₀ * q₀ = 1 → q₁ ≠ 1 → q₁ ≠ q₀ →
      SemidirectProduct.inr (φ := semidirectMulHom n) q₁ ∉
        ψ.toMonoidHom.ker ⊔
          Subgroup.closure {SemidirectProduct.inr (φ := semidirectMulHom n) q₀} :=
    fun hq₀ h1 hq hmem ↦ (right_eq_one_or_of_mem_ker_sup hq₀ hmem).elim h1 hq
  have hy_mem : y ∈ H_y := Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton _))
  have hz_mem : z ∈ H_z := Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton _))
  have hyz_mem : yz ∈ H_yz :=
    Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton _))
  have hnot_ker : ∀ {q₀ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)}, q₀ ≠ 1 →
      SemidirectProduct.inr (φ := semidirectMulHom n) q₀ ∉ ψ.toMonoidHom.ker := by
    intro q₀ hq₀ hk
    have hkr : SemidirectProduct.inr (φ := semidirectMulHom n) q₀ = 1 := hk
    exact hq₀ (congrArg SemidirectProduct.right hkr)
  let x := SemidirectProduct.inl (φ := semidirectMulHom n) (Multiplicative.ofAdd (1 : ZMod n))
  have hx_ker : x ∈ ψ.toMonoidHom.ker := rfl
  have hx_not_fix : x ∉ ψ.fixedSubgroup := by
    intro hx
    have hleft : (1 : Multiplicative (ZMod n)) = Multiplicative.ofAdd (1 : ZMod n) :=
      congrArg SemidirectProduct.left (show SemidirectProduct.inr x.right = x from hx)
    have h01 : (0 : ZMod n) = (1 : ZMod n) := congrArg Multiplicative.toAdd hleft
    have : Fact (1 < n) := ⟨hn1⟩
    exact one_ne_zero h01.symm
  have hhat : centerPullbackSubgroup ψ = ψ.fixedSubgroup :=
    semidirectAbelianMap_centerPullback_eq_of_odd hn
  refine ⟨⟨fun h ↦ hnot (by decide) (by decide) (by decide) (h ▸ hy_mem),
      fun h ↦ hnot (by decide) (by decide) (by decide) (h ▸ hy_mem),
      fun h ↦ hnot (by decide) (by decide) (by decide) (h ▸ hz_mem)⟩,
    ⟨semidirectAbelianMap_commutatorPhiLe_sup n _,
      semidirectAbelianMap_commutatorPhiLe_sup n _,
      semidirectAbelianMap_commutatorPhiLe_sup n _⟩,
    ⟨fun h ↦ hnot_ker (by decide) (h ▸ hy_mem),
      fun h ↦ hx_not_fix (h ▸ Subgroup.mem_sup_left hx_ker),
      fun h ↦ hx_not_fix (hhat ▸ h ▸ Subgroup.mem_sup_left hx_ker)⟩,
    ⟨fun h ↦ hnot_ker (by decide) (h ▸ hz_mem),
      fun h ↦ hx_not_fix (h ▸ Subgroup.mem_sup_left hx_ker),
      fun h ↦ hx_not_fix (hhat ▸ h ▸ Subgroup.mem_sup_left hx_ker)⟩,
    ⟨fun h ↦ hnot_ker (by decide) (h ▸ hyz_mem),
      fun h ↦ hx_not_fix (h ▸ Subgroup.mem_sup_left hx_ker),
      fun h ↦ hx_not_fix (hhat ▸ h ▸ Subgroup.mem_sup_left hx_ker)⟩⟩

end Examples

end Papers.arxiv_2501_17624
