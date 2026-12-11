-- trureturing-ref: d7e5477d10c6685cc0562e5a0c26df47c5dcb9e0
import Target
import D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles

/-
The Trureturing import is pinned to d7e5477d10c6685cc0562e5a0c26df47c5dcb9e0.
Target.lean is the leanStatement field of publication-request.json.
-/

open D5.S3.Combinatorics.SpectralGraph.CommonAnchorPrescribedSignAngles
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSpectralAngles

private theorem michel_signed_support_iff {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    MichelPrescribedSigns.signedSupport T shift ret A ↔ SignedSupport T shift ret A := by
  simp only [MichelPrescribedSigns.signedSupport, MichelPrescribedSigns.allowedArc,
    SignedSupport, ExactSupport, AllowedArc, Finset.mem_insert]

private theorem michel_angle_test_iff {n : ℕ} (T : Finset (Fin (n + 1)))
    (shift ret : Fin (n + 1) → ℝ) (θ : ℝ) :
    AngleCriterion T shift ret θ ↔ MichelPrescribedSigns.angleTest T shift ret θ := by
  first
  | rfl
  | simp only [AngleCriterion, MichelPrescribedSigns.angleTest,
      MichelPrescribedSigns.cycleSign, cycleSign, MichelPrescribedSigns.scalarTest,
      signedAngleCriterion, mul_comm, and_comm, and_left_comm, and_assoc,
      or_comm, or_left_comm, or_assoc]

private theorem michel_grid_disjoint {N : ℕ} {U : Set ℝ}
    (hU : Disjoint U (MichelPrescribedSigns.angleGrid N)) :
    Disjoint U (angleGrid N) := by
  first
  | exact hU
  | simpa only [MichelPrescribedSigns.angleGrid, angleGrid, and_assoc,
      and_comm, and_left_comm, eq_comm, mul_comm] using hU

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ T hT shift ret hs ht
  have hs' : ∀ k, IsEdgeSign (shift k) := hs
  have ht' : ∀ k, IsEdgeSign (ret k) := ht
  constructor
  · intro θ r _ _ hr
    simpa only [MichelPrescribedSigns.realizes, michel_signed_support_iff,
      ← michel_angle_test_iff] using signed_spectral_angle T hT shift ret hs' ht' θ r hr
  · intro U hU hInside hGrid θ φ hθ hφ r t hr htpos
    have hGrid' := michel_grid_disjoint hGrid
    simpa only [MichelPrescribedSigns.realizes, michel_signed_support_iff] using
      signed_spectral_angle_iff_on_grid_cell T hT shift ret hs' ht'
        hU hInside hGrid' hθ hφ r t hr htpos
