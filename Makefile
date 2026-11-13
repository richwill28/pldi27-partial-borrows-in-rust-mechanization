# Proofs and examples build without the repository's development tools.
all: CoqMakefile
	+$(MAKE) -f CoqMakefile all

theorems: CoqMakefile
	+$(MAKE) -f CoqMakefile proofs/vanilla/big_theorems/Main.vo proofs/views/big_theorems/Main.vo

assumptions: theorems
	rocq c -R . Mechanization checks/Assumptions.v

check: theorems
	rocqchk -silent -R . Mechanization Mechanization.proofs.vanilla.big_theorems.Main Mechanization.proofs.views.big_theorems.Main

CoqMakefile: _CoqProject
	rocq makefile -f _CoqProject -o CoqMakefile

clean:
	@if [ -f CoqMakefile ]; then $(MAKE) -f CoqMakefile cleanall; fi
	rm -f CoqMakefile CoqMakefile.conf .CoqMakefile.d
	rm -f checks/Assumptions.vo checks/Assumptions.vos checks/Assumptions.vok checks/Assumptions.glob checks/.Assumptions.aux

.PHONY: all theorems assumptions check clean
