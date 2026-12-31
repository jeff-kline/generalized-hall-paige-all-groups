#!/bin/sh
# Compile and run one checker at a time. This script never fetches data.
set -eu
umask 077
cd "$(dirname "$0")"
targets="first14 on-fi22-co2 fi23-ly-co1-hn fi24 j4 th b m"
[ "$#" = 1 ] || { echo "usage: sh run.sh {all|$targets}" >&2; exit 2; }
case "$1" in
 all) set -- $targets ;;
 *) case " $targets " in *" $1 "*) : ;; *) echo "unknown case" >&2; exit 2 ;; esac ;;
esac
ruby -rdigest -e '
File.foreach("SHA256SUMS") do |row|
  hash,path=row.chomp.split("  ",2)
  abort("Integrity check failed: "+path) unless Digest::SHA256.file(path).hexdigest==hash
end'
for target do
    echo "BEGIN $target"
    ruby inputs.rb check "$target"
    (
    cd "$target"
    build=$(mktemp -d ./.verify.XXXXXXXX)
    trap 'rm -f "$build/verify"; rmdir "$build"' EXIT
    compile_checker() {
        echo "Building $1.cpp"
        (ulimit -t "$2"; clang++ -std=c++17 -O3 -UNDEBUG "$1.cpp" -o "$build/verify")
    }
    check_case() {
        limit=$1; shift
        (ulimit -t "$limit"; "$build/verify" "$@")
    }
    case "$target" in
    first14)
        ruby arithmetic.rb
        ruby incidences.rb
        for program in iso verify checkoct checkj checkmath hscheck; do
            compile_checker "$program" 45
            check_case 90
        done
        compile_checker checkodd 45
        check_case 90 J3d2 6
        check_case 90 McLd2 4
        check_case 90 Hed2 9
        for program in hesix rucheck rufree cocheck supcheck; do
            compile_checker "$program" 45
            check_case 90
        done
        compile_checker sufree 45
        check_case 90 1
        check_case 90 3 ;;
    on-fi22-co2)
        ruby templates.rb
        for program in pcheck free special; do
            compile_checker "$program" 45
            check_case 90
        done
        compile_checker fverify 60
        check_case 90
        compile_checker cverify 60
        check_case 100 ;;
    fi23-ly-co1-hn)
        ruby orbitals.rb
        for program in fi23 coco hncheck; do
            compile_checker "$program" 65
            check_case 280
        done ;;
    fi24) compile_checker check24 60; check_case 150 ;;
    j4) ruby orders.rb; compile_checker jreg 50; check_case 60 ;;
    th) compile_checker thverify 135; check_case 135 ;;
    b|m) ruby check.rb ;;
    *) exit 2 ;;
    esac
    )
    echo "PASS $target"
done
