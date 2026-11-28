import Kuramoto

/-! Read-only inspection of compiled declarations for the independent statement audit. -/
set_option pp.universes true in
#check @Kuramoto.synchronized_of_connectivity
#check Kuramoto.explicitSynchronizationBound
#check Kuramoto.torusSynchronizationBound
#check Kuramoto.criticalConnectivity_le_explicit
#print Kuramoto.ExplicitSynchronizationBound
#print Kuramoto.TorusSynchronizationBound
#print Kuramoto.connectivity
#print Kuramoto.energy
#print Kuramoto.torusEnergy
#print Kuramoto.Synchronized
#print Kuramoto.SynchronizingThreshold
#print Kuramoto.sufficientThresholds
#print Kuramoto.criticalConnectivity
#print IsLocalMin
#print IsMinFilter
#print Real.Angle
#print axioms Kuramoto.synchronized_of_connectivity
#print axioms Kuramoto.torusSynchronizationBound
#print axioms Kuramoto.criticalConnectivity_le_explicit
