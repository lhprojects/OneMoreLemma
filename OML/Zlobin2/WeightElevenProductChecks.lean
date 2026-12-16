import OML.Zlobin2.WeightElevenProducts

namespace Zlobin2

set_option maxHeartbeats 0 in
/-- The two arithmetic checks are evaluated by Lean's compiler. The coverage
and correctness of the checker are proved independently in WeightElevenProducts. -/
theorem weightElevenProductChecks :
    (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true ∧
      (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true := by
  decide +native

theorem weightElevenShuffleChecks :
    (List.range 5).all (fun j => weightElevenCheckShuffleSplit (j + 1)) = true :=
  weightElevenProductChecks.1

theorem weightElevenStuffleChecks :
    (List.range 5).all (fun j => weightElevenCheckStuffleSplit (j + 1)) = true :=
  weightElevenProductChecks.2

theorem weightEleven_shuffle_vanishes (u v : Word) (hu : u ≠ []) (hv : v ≠ []) :
    ((shuffle u v).map weightElevenCoefficient).sum = 0 :=
  weightEleven_shuffle_of_short_checks weightElevenShuffleChecks u v hu hv

theorem weightEleven_stuffle_vanishes (u v : List Block) (hu : u ≠ []) (hv : v ≠ []) :
    (((stuffle u v).map encode).map weightElevenCoefficient).sum = 0 :=
  weightEleven_stuffle_of_short_checks weightElevenStuffleChecks u v hu hv

end Zlobin2
